import TimeTravelZF.TripAgreementProofTreeDepthCeiling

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
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}

namespace Bank

def next (N : Term n) (bound : Proof Δ (validAt (count s) i)) :
    Proof Δ (above (roof N s) i (count s)) := by
  have e := (countNext (Δ := Δ) N s .zero).symmEq
  exact certify (.conjIntro (replaceBound e (.refl _) (withinNext bound))
    (.conjIntro (replaceBound e (.refl _) (withinSelf _)) (roofAbove N bound)))
    (newSlot N s .zero) (freshFlag N s)

def preserve (N : Term n) (ok : Proof Δ (above s i j)) :
    Proof Δ (above (roof N s) i j) :=
  certify (bornEdge N .zero (.conjLeft ok)) (Birth.oldSlot N .zero (.conjLeft (.conjRight ok)))
    (.conjRight (.conjRight ok))

def consecutive (N s : Term n) :
    Proof Δ (above (loop N s (.numeral 3)) (count s) (.unary .succ (count s))) := by
  have e := (countNext (Δ := Δ) N s .zero).symmEq
  have step := next (Δ := Δ) (s := roof N s) (i := count s) N
    (replaceBound e (.refl _) (withinSelf _))
  have a := (loopNext (Δ := Δ) N s .zero).eqTrans
    (mapThree Program.birth (.refl _) (loopZero _ _) (.refl _))
  have b := (loopNext (Δ := Δ) N s .one).eqTrans
    (mapThree Program.birth (.refl _) a (.refl _))
  have c := (loopNext (Δ := Δ) N s (.numeral 2)).eqTrans
    (mapThree Program.birth (.refl _) b (.refl _))
  exact move c (.refl _) e (preserve N step)

def created (N s g : Term n) :
    let m := count s
    Proof Δ (above (Multi.bankBoard N s g) (plus m (.numeral 3)) (plus m (.numeral 4))) := by
  let x := index s g
  have len := (growIns.widthEq (Δ := Δ) (.numeral 3) (beginIns N s x (.numeral 3))).eqTrans
    (mapTwo .add (mapOne Lists.size (prepareDots N s x (.numeral 3))) (.refl _))
  have high := (addSucc (Δ := Δ) (count s) (.numeral 3)).eqTrans (mapOne .succ len.symmEq)
  exact draw N (Multi.bankBase s) .one (move (.refl _) len.symmEq high
    (consecutive N (mid N s x (.numeral 3))))
end Bank
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
