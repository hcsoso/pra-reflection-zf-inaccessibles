import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanAscent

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
namespace Ledger
variable {labels next flag mark : Term n}
namespace Seal.IssueOrder

def move (eq : Proof Δ (.eq t s)) (len : Proof Δ (.eq b a)) (h : Proof Δ (Steps.valid s a k)) :
    Proof Δ (Steps.valid t b k) :=
  (mapTwo (Inputs.check Steps.test) (.refl _) (mapTwo .pairCode eq len)).eqTrans h

def birth (N x : Term n) (h : Proof Δ (Steps.valid s a k)) :
    Proof Δ (Steps.valid (born N s x) a k) :=
  Inputs.certify (.impIntro (Steps.give (bornEdge _ _ (Steps.read (PRA.under _ h) assumeEq))))

def finish (N l : Term n) (h : Proof Δ (Steps.valid s a k)) :
    Proof Δ (Steps.valid (loop N s l) a k) :=
  Inputs.certify (.impIntro (Steps.give (growLoop.edges l (loopZero N s)
    (Steps.read (PRA.under _ h) assumeEq))))

def insert (N : Term n) (h : Proof Δ (Bank.above s x i)) :
    Proof Δ (Bank.above (born N s (.unary .succ x)) (count s) i) := by
  have step := TriggerDraw.stepDown N (a := Anchor.point s i) (x := x)
    ⟨.conjLeft h,.conjLeft (.conjRight h),.conjRight (.conjRight h)⟩
  exact Bank.certify step.edge step.top step.roof

def stage (N s x k : Term n) := ins N (pair s x) (.unary .succ k)

def sizeAt (N s x k : Term n) :
    Proof Δ (.eq (count (stage N s x k)) (plus (count s) (.unary .succ k))) :=
  growIns.widthEq _ ((insZero _ _).eqTrans (pairFields.left _ _))

def first (N s x : Term n) :
    Proof Δ (.eq (stage N s x .zero) (born N s (.unary .succ x))) :=
  (insNext N _ .zero).eqTrans (mapThree Program.birth (.refl _)
    ((insZero _ _).eqTrans (pairFields.left _ _)) (TriggerDraw.firstBase _ _ _))

def equation (N s x k : Term n) :
    Proof Δ (.eq (stage N s x (.unary .succ k))
      (born N (stage N s x k) (.unary .succ (plus (count s) k)))) := by
  have base := (mapOne .rightCode (accNext (Δ := Δ) N (pair s x) k)).eqTrans
    (pairFields.right _ _)
  have len := growIns.widthEq (Δ := Δ) k
    ((insZero N (pair s x)).eqTrans (pairFields.left _ _))
  exact (insNext _ _ _).eqTrans (mapThree Program.birth (.refl _) (.refl _)
    (mapOne .succ (base.eqTrans len)))

def claim (N s x i k : Term n) :=
  Formula.conj (Steps.valid (stage N s x k) (count s) k)
    (Bank.above (stage N s x k) (plus (count s) k) i)

def start (N : Term n) (h : Proof Δ (Bank.above s x i)) :
    Proof Δ (claim N s x i .zero) :=
  .conjIntro (Inputs.empty _ _) (Bank.move (first _ _ _) (addZero _) (.refl _) (insert N h))

def advance (h : Proof Δ (claim N s x i k)) :
    Proof Δ (claim N s x i (.unary .succ k)) := by
  let p := plus (count s) k
  have e := equation (Δ := Δ) N s x k
  have len := sizeAt (Δ := Δ) N s x k
  have roof := Proof.conjRight h
  have edge := TriggerDraw.stepUp N (Proof.conjLeft (Proof.conjLeft roof))
  have last := TriggerDraw.shiftEdge (.refl _) len edge
  have pre := birth N (.unary .succ p) (Proof.conjLeft h)
  exact .conjIntro (move e (.refl _) ((Inputs.yes (Steps.give last)).eqTrans pre))
    (Bank.move e len.symmEq (.refl _) (insert N roof))

end Seal.IssueOrder
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
