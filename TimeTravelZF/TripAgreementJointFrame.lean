import TimeTravelZF.TripAgreementJointTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Joint
structure Rule (u v w : Term n) where
  slot : ∀ {Γ : List (Formula n)} {r i j : Term n},
    Proof Γ (atSlot u r i j) → Proof Γ (atSlot v r i j) → Proof Γ (atSlot w r i j)

/-- A local rule may use evidence fixed throughout the walk, for
example the images of the saved slots in the current history. -/
structure Conditional (u v w : Term n) (E : Formula n) where
  slot : ∀ {Γ : List (Formula n)} {r i j : Term n}, Proof Γ E →
    Proof Γ (atSlot u r i j) → Proof Γ (atSlot v r i j) → Proof Γ (atSlot w r i j)

variable {E : Formula n}

def Conditional.atoms (H : Conditional u v w E) (e : Proof Δ E) (A : Proof Δ (ObjectWalk.atoms f g r u))
    (B : Proof Δ (ObjectWalk.atoms f g r v)) : Proof Δ (ObjectWalk.atoms f g r w) := by
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro (.impIntro ?_)) (.impIntro ?_))
  · let P := Internal.lower (.numeral 2) (hd f)
    have l := Proof.impElim (.conjLeft (PRA.under P A)) assumeEq
    have q := Proof.impElim (.conjLeft (PRA.under P B)) assumeEq
    exact .conjIntro (H.slot (PRA.under P e) (.conjLeft l) (.conjLeft q)) (H.slot (PRA.under P e) (.conjRight l) (.conjRight q))
  · let P := Internal.lower (hd f) (.numeral 3)
    let Q := Internal.lower (.numeral 4) (hd f)
    have l := Proof.impElim (.conjLeft (.conjRight (PRA.under P A))) assumeEq
    have q := Proof.impElim (.conjLeft (.conjRight (PRA.under P B))) assumeEq
    exact H.slot (PRA.under Q (PRA.under P e)) (.impElim (PRA.under Q l) assumeEq) (.impElim (PRA.under Q q) assumeEq)
  · exact H.slot (PRA.under _ e) (.impElim (.conjRight (.conjRight (PRA.under _ A))) assumeEq)
      (.impElim (.conjRight (.conjRight (PRA.under _ B))) assumeEq)

structure Frame (Δ : List (Formula n)) (f r g t u v w : Term n) where
  hyp : Formula n
  rule : Conditional u v w hyp
  evidence : Proof Δ hyp
  ih : Proof Δ (below u v w (addr f r g t))
  L : Proof Δ (Internal.lower r f)
  R : Proof Δ (Internal.lower t g)
  A : Proof Δ (ObjectWalk.check f r g t u)
  B : Proof Δ (ObjectWalk.check f r g t v)

variable (H : Frame Δ f r g t u v w)
include H

def Frame.weaken (P : Formula n) : Frame (P :: Δ) f r g t u v w :=
  ⟨H.hyp,H.rule,PRA.under P H.evidence,PRA.under P H.ih,PRA.under P H.L,PRA.under P H.R,PRA.under P H.A,PRA.under P H.B⟩

def Frame.child (l : Proof Δ (Internal.lower f (.unary .succ i)))
    (m : Proof Δ (Internal.lower g (.unary .succ j)))
    (A : Proof Δ (access f r g t u i r j t)) (B : Proof Δ (access f r g t v i r j t)) :
    Proof Δ (access f r g t w i r j t) := by
  have lt := simple H.L H.R l m
  exact insert lt (earlier H.ih lt (extendBound H.L (withinPrev l)) (extendBound H.R (withinPrev m))
    (resolve lt A) (resolve lt B))

def Frame.binder (l : Proof Δ (Internal.lower f (.unary .succ i)))
    (m : Proof Δ (Internal.lower g (.unary .succ j)))
    (A : Proof Δ (access f r g t u i (.unary .pred r) j (.unary .pred t)))
    (B : Proof Δ (access f r g t v i (.unary .pred r) j (.unary .pred t))) :
    Proof Δ (access f r g t w i (.unary .pred r) j (.unary .pred t)) := by
  have lt := deeper H.L H.R l m
  exact insert lt (earlier H.ih lt (prevAllowance (extendBound H.L l)) (prevAllowance (extendBound H.R m))
    (resolve lt A) (resolve lt B))
end Joint
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
