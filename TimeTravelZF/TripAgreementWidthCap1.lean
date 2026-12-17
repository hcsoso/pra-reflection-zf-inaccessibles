import TimeTravelZF.TripAgreementWidthCap0

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan
namespace Capped
open ObjectWalk Occurrence Inputs


structure Rule (u w : Term n) (E : Formula n) where
  slot : ∀ {Γ : List (Formula n)} {r i : Term n}, Proof Γ E → Proof Γ (Internal.lower (fst u) r) →
    Proof Γ (atSlot u r i i) → Proof Γ (atSlot w r i i)

def Rule.atoms {E : Formula n} (H : Rule u w E) (e : Proof Δ E) (cap : Proof Δ (Internal.lower (fst u) r))
    (A : Proof Δ (ObjectWalk.atoms f f r u)) : Proof Δ (ObjectWalk.atoms f f r w) := by
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro (.impIntro ?_)) (.impIntro ?_))
  · let P := Internal.lower (.numeral 2) (hd f)
    have l := Proof.impElim (.conjLeft (PRA.under P A)) assumeEq
    exact .conjIntro (H.slot (PRA.under P e) (PRA.under P cap) (.conjLeft l)) (H.slot (PRA.under P e) (PRA.under P cap) (.conjRight l))
  · let P := Internal.lower (hd f) (.numeral 3)
    let Q := Internal.lower (.numeral 4) (hd f)
    have l := Proof.impElim (.conjLeft (.conjRight (PRA.under P A))) assumeEq
    exact H.slot (PRA.under Q (PRA.under P e)) (PRA.under Q (PRA.under P cap)) (.impElim (PRA.under Q l) assumeEq)
  · exact H.slot (PRA.under _ e) (PRA.under _ cap) (.impElim (.conjRight (.conjRight (PRA.under _ A))) assumeEq)

structure Frame (Δ : List (Formula n)) (f r u w : Term n) where
  hyp : Formula n
  rule : Rule u w hyp
  evidence : Proof Δ hyp
  ih : Proof Δ (below u w (pair f r))
  cap : Proof Δ (Internal.lower (fst u) r)
  L : Proof Δ (Internal.lower r f)
  A : Proof Δ (ObjectWalk.check f r f r u)

variable (H : Frame Δ f r u w)
include H

def Frame.weaken (P : Formula n) : Frame (P :: Δ) f r u w :=
  ⟨H.hyp,H.rule,PRA.under P H.evidence,PRA.under P H.ih,PRA.under P H.cap,PRA.under P H.L,PRA.under P H.A⟩

def Frame.child (l : Proof Δ (Internal.lower f (.unary .succ i)))
    (A : Proof Δ (access f r f r u i r i r)) : Proof Δ (access f r f r w i r i r) := by
  have lt := simple H.L H.L l l
  exact insert lt (earlier H.ih (sameLevel H.L l) (extendBound H.L (withinPrev l)) H.cap (resolve lt A))

def Frame.binder (l : Proof Δ (Internal.lower f (.unary .succ i)))
    (A : Proof Δ (access f r f r u i (.unary .pred r) i (.unary .pred r))) :
    Proof Δ (access f r f r w i (.unary .pred r) i (.unary .pred r)) := by
  have live := positiveOf (extendBound (extendBound H.L l) (incBound (fitOfGap (zeroAdd i))))
  have e := Proof.impElim (zeroCases r) live
  have cap := extendBound H.cap (withinPrev (replaceBound (.refl _) e (withinSelf r)))
  have lt := ObjectWalk.deeper H.L H.L l l
  exact insert lt (earlier H.ih (TreeScan.underBinder H.L l)
    (prevAllowance (extendBound H.L l)) cap (resolve lt A))

open Pass (smallerBody smallerLeft smallerRight)

def Frame.both (tag : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (.conj (access f r f r w (lhs f) r (lhs f) r)
      (access f r f r w (rhs f) r (rhs f) r)) := by
  have l := Proof.impElim (.conjLeft (.conjRight (children H.A))) tag
  exact .conjIntro (H.child (smallerLeft tag) (.conjLeft l))
    (H.child (smallerRight tag) (.conjRight l))

def Frame.run : Proof Δ (ObjectWalk.check f r f r w) := by
  have A := Proof.conjRight (expose H.A)
  have l := children H.A
  refine ObjectWalk.pack (.conjIntro (.refl _) (.conjIntro (.conjLeft A)
    (.conjIntro (H.rule.atoms H.evidence H.cap (.conjLeft (.conjRight A)))
      (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ((H.weaken _).both assumeEq))
        (.conjIntro (.impIntro ?_) (.impIntro ?_)))))))
  · exact (H.weaken _).child (smallerBody (m := 7) assumeEq)
      (.impElim (PRA.under _ (.conjLeft l)) assumeEq)
  · exact (H.weaken _).binder (smallerBody (m := 9) assumeEq)
      (.impElim (PRA.under _ (.conjLeft (.conjRight (.conjRight l)))) assumeEq)
  · exact (H.weaken _).child (smallerBody (m := 10) assumeEq)
      (.impElim (PRA.under _ (.conjRight (.conjRight (.conjRight l)))) assumeEq)
end Capped
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
