import TimeTravelZF.TripAgreementTripleTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Triple
variable {E : Formula n}

structure Rule (u v a b w : Term n) (E : Formula n) where
  apply : ∀ {Γ : List (Formula n)} {r p i j l : Term n}, Proof Γ E →
    Proof Γ (.eq (Rename.depth u r) (Rename.depth v p)) →
    Proof Γ (atSlot u r i j) → Proof Γ (atSlot v p l j) →
    Proof Γ (atSlot a r i j) → Proof Γ (atSlot b p l j) → Proof Γ (atSlot w r i l)

structure Frame (Δ : List (Formula n)) (f r g t h p u v a b w : Term n) where
  hyp : Formula n
  rule : Rule u v a b w hyp
  evidence : Proof Δ hyp
  ih : Proof Δ (below u v a b w (key f r g t h p))
  L : Rename.Room Δ f r u
  M : Proof Δ (Internal.lower t g)
  R : Rename.Room Δ h p v
  depth : Proof Δ (.eq (Rename.depth u r) (Rename.depth v p))
  A : Proof Δ (ObjectWalk.check f r g t u)
  B : Proof Δ (ObjectWalk.check h p g t v)
  C : Proof Δ (ObjectWalk.check f r g t a)
  D : Proof Δ (ObjectWalk.check h p g t b)

def ready (rule : Rule u v a b w E) (e : Proof Δ E)
    (ih : Proof Δ (below u v a b w (key f r g t h p)))
    (old : Proof Δ (premise f r g t h p u v a b)) : Frame Δ f r g t h p u v a b w := by
  have X := Proof.conjRight (Proof.conjRight old)
  have Y := Proof.conjRight (Proof.conjRight X)
  have Z := Proof.conjRight (Proof.conjRight Y)
  have W := Proof.conjRight (Proof.conjRight Z)
  exact ⟨E,rule,e,ih,⟨.conjLeft old,.conjLeft (.conjRight old)⟩,.conjLeft X,
    ⟨.conjLeft (.conjRight X),.conjLeft Y⟩,.conjLeft (.conjRight Y),
    .conjLeft Z,.conjLeft (.conjRight Z),.conjLeft W,.conjRight W⟩

def assemble (L : Rename.Room Δ f r u) (M : Proof Δ (Internal.lower t g)) (R : Rename.Room Δ h p v)
    (depth : Proof Δ (.eq (Rename.depth u r) (Rename.depth v p)))
    (A : Proof Δ (ObjectWalk.check f r g t u)) (B : Proof Δ (ObjectWalk.check h p g t v))
    (C : Proof Δ (ObjectWalk.check f r g t a)) (D : Proof Δ (ObjectWalk.check h p g t b)) :
    Proof Δ (premise f r g t h p u v a b) :=
  .conjIntro L.fits (.conjIntro L.cap (.conjIntro M (.conjIntro R.fits (.conjIntro R.cap
    (.conjIntro depth (.conjIntro A (.conjIntro B (.conjIntro C D))))))))

variable (H : Frame Δ f r g t h p u v a b w)
include H
def Frame.weaken (P : Formula n) : Frame (P :: Δ) f r g t h p u v a b w :=
  ⟨H.hyp,H.rule,PRA.under P H.evidence,PRA.under P H.ih,
    ⟨PRA.under P H.L.fits,PRA.under P H.L.cap⟩,PRA.under P H.M,
    ⟨PRA.under P H.R.fits,PRA.under P H.R.cap⟩,PRA.under P H.depth,
    PRA.under P H.A,PRA.under P H.B,PRA.under P H.C,PRA.under P H.D⟩

def Frame.tag : Proof Δ (.eq (hd f) (hd g)) := .conjLeft (expose H.A)
def Frame.other : Proof Δ (.eq (hd f) (hd h)) :=
  H.tag.eqTrans (Proof.conjLeft (expose H.B)).symmEq

def Frame.child (I : Proof Δ (Internal.lower f (.unary .succ i)))
    (J : Proof Δ (Internal.lower g (.unary .succ j))) (K : Proof Δ (Internal.lower h (.unary .succ k)))
    (A : Proof Δ (access f r g t u i r j t))
    (B : Proof Δ (access h p g t v k p j t))
    (C : Proof Δ (access f r g t a i r j t))
    (D : Proof Δ (access h p g t b k p j t)) :
    Proof Δ (access f r h p w i r k p) := by
  have L := simple H.L.fits H.M I J
  have R := simple H.R.fits H.M K J
  have step := Compare.smaller L (sameLevel H.R.fits K)
  exact insert (simple H.L.fits H.R.fits I K) (earlier H.ih step
    (assemble (H.L.below I) (extendBound H.M (withinPrev J)) (H.R.below K)
      H.depth
      (resolve L A) (resolve R B) (resolve L C) (resolve R D)))

def Frame.binder (I : Proof Δ (Internal.lower f (.unary .succ i)))
    (J : Proof Δ (Internal.lower g (.unary .succ j))) (K : Proof Δ (Internal.lower h (.unary .succ k)))
    (A : Proof Δ (access f r g t u i (.unary .pred r) j (.unary .pred t)))
    (B : Proof Δ (access h p g t v k (.unary .pred p) j (.unary .pred t)))
    (C : Proof Δ (access f r g t a i (.unary .pred r) j (.unary .pred t)))
    (D : Proof Δ (access h p g t b k (.unary .pred p) j (.unary .pred t))) :
    Proof Δ (access f r h p w i (.unary .pred r) k (.unary .pred p)) := by
  have L := deeper H.L.fits H.M I J
  have R := deeper H.R.fits H.M K J
  have step := Compare.smaller L (TreeScan.underBinder H.R.fits K)
  exact insert (deeper H.L.fits H.R.fits I K) (earlier H.ih step
    (assemble (H.L.bind I) (prevAllowance (extendBound H.M J)) (H.R.bind K)
      ((H.L.deeper I).eqTrans ((mapOne .succ H.depth).eqTrans (H.R.deeper K).symmEq))
      (resolve L A) (resolve R B) (resolve L C) (resolve R D)))
end Triple
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
