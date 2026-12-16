import TimeTravelZF.TripAgreementProofTreePathBound

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

/-- The second projection reserves space for the largest path.
A child spends one unit of fuel irrespective of its frame size. -/
def radius (H d : Term n) := plus (limit H) d
def addr (H d p : Term n) := pair p (radius H d)
def depth (H d : Term n) := Term.binary .sub H d
def allowed (H d p c : Term n) :=
  Formula.conj (Internal.lower H d)
    (.conj (Internal.lower d c) (Internal.lower (limit (depth H d)) p))

variable {H : Term n}

def root (c : Term n) : Proof Δ (allowed c c .zero c) :=
  .conjIntro (withinSelf _) (.conjIntro (withinSelf _) (fitOfGap (zeroAdd _)))

def inside (ok : Proof Δ (allowed H d p c)) :
    Proof Δ (Internal.lower (radius H d) p) := by
  have e := (addComm d (depth H d)).symmEq.eqTrans (Proof.conjLeft ok)
  exact extendBound (fitOfGap (Proof.refl (plus (limit H) d)))
    (extendBound (monotone (fitOfGap e)) (.conjRight (.conjRight ok)))

def nonempty (ok : Proof Δ (allowed H d p c)) (lt : Proof Δ (Internal.lower c (.unary .succ b))) :
    Proof Δ (nonzeroTerm d) :=
  positiveOf (extendBound (Proof.conjLeft (Proof.conjRight ok))
    (extendBound lt (incBound (fitOfGap (zeroAdd b)))))

def down (ok : Proof Δ (allowed H d p c)) (lt : Proof Δ (Internal.lower c (.unary .succ b)))
    (bit : Proof Δ (Internal.lower .one i)) :
    Proof Δ (allowed H (.unary .pred d) (push i p) b) := by
  have e := Proof.impElim (zeroCases d) (nonempty ok lt)
  have le := replaceBound (.refl _) e (Proof.conjLeft ok)
  have dep := Rename.descendDepth (Proof.conjLeft ok) (nonempty ok lt)
  have cap := capacity (extendBound (unit (depth H d)) bit) (Proof.conjRight (Proof.conjRight ok))
  exact .conjIntro (withinPrev le) (.conjIntro
    (prevAllowance (extendBound (.conjLeft (.conjRight ok)) lt))
    (replaceBound (mapTwo limitCode dep.symmEq (.refl _)) (.refl _) cap))

def smaller (ok : Proof Δ (allowed H d p c)) (lt : Proof Δ (Internal.lower c (.unary .succ b)))
    (bit : Proof Δ (Internal.lower .one i)) :
    Proof Δ (Internal.lower (addr H d p)
      (.unary .succ (addr H (.unary .pred d) (push i p)))) := by
  have eq := (mapTwo .add (Proof.refl (limit H)) (Proof.impElim (zeroCases d)
    (nonempty ok lt))).eqTrans (addSucc _ _)
  have mid := fitOfGap (mapTwo .add (mapTwo .mul eq.symmEq eq.symmEq) (Proof.refl p))
  exact extendBound (keyFloor (inside ok)) (extendBound mid (keyCeiling (inside (down ok lt bit))))

def left (ok : Proof Δ (allowed H d p (node f a b))) :
    Proof Δ (Internal.lower (addr H d p)
      (.unary .succ (addr H (.unary .pred d) (push .zero p)))) :=
  smaller ok (leftSmaller f a b) (fitOfGap (zeroAdd _))

def right (ok : Proof Δ (allowed H d p (node f a b))) :
    Proof Δ (Internal.lower (addr H d p)
      (.unary .succ (addr H (.unary .pred d) (push .one p)))) :=
  smaller ok (rightSmaller f a b) (withinSelf _)
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
