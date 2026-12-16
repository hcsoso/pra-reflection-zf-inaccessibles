import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumRebase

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

namespace Minimum

/-- The first slot belongs to the original receiver. Each following
slot stores the denial with its own bound written into the test. -/
def entryCode : Program 2 :=
  let index : Program 2 := .proj 0
  let arg : Program 2 := .proj 1
  let numeral := (Internal.walk numeralStep).apply₂ index (Lowering.fixed 1 (.zero 2))
  let test := Lowering.fixed 7 (pairCode.apply₂ (leftCode.apply₁ arg) numeral)
  Lowering.fixed 8 (Lowering.fixed 11
    (Lowering.fixed 9 (pairCode.apply₂ test (rightCode.apply₁ arg))))

def parameters (A : F) : Term n := pair (val (num (.var 0))) (rest A)
def receiver (A : F) : Term n := neg (val (form (Aux.leastNumber A).liftN))
def contextAt (A : F) (j : Term n) :=
  push (receiver A) (mapped entryCode (indices j) (parameters A))

def entryEq (A : F) (i : Term n) :
    Proof Δ (.eq (.binary entryCode i (parameters A)) (neg (trial A i))) := by
  let ys := Path.binaryArgs i (parameters A)
  have a : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have b : Proof Δ (.eq (.app (.proj 1) ys) (parameters A)) := .equation (.proj 1 ys)
  have lit := binaryComp (Internal.walk numeralStep) _ _ ys a
    (fixedEq 1 (.equation (.zero ys)))
  have test := fixedEq 7 (binaryComp .pairCode _ _ ys
    ((unaryComp .leftCode _ ys b).eqTrans (pairFields.left _ _)) lit)
  exact fixedEq 8 (fixedEq 11 (fixedEq 9 (binaryComp .pairCode _ _ ys test
    ((unaryComp .rightCode _ ys b).eqTrans (pairFields.right _ _)))))

def entrySlot (A : F) (lt : Proof Δ (Internal.lower j (.unary .succ i))) :
    Proof Δ (Travel.slot (contextAt A j) (.unary .succ i) (neg (trial A i))) :=
  Track.behind _ ((mappedSlot entryCode (parameters A) (rangeSlot lt)).eqTrans
    (mapOne .succ (entryEq A i)))

def indexed (rows : Proof Δ (Context.checks N p s log y ctx xs cs))
    (tag : Proof Δ (Travel.slot ctx i f)) (payload : Proof Δ (Travel.slot xs i x)) :
    Proof Δ (Context.usable N p s log y f x (Env.get cs i)) :=
  Context.take (Inputs.change (Inputs.value tag) (Inputs.value payload) (.refl _)
    (Inputs.atRow rows (inside tag)))

def recovered (A : F) (w i x cs : Term n) :=
  rewritten (question A) x (frame w i) (Env.get cs (.unary .succ i))

/-- The physical record may have been transported since the stack was saved.
Only its current slot is needed. -/
def readEarlier (A : F) (labels : Term n)
    (rows : Proof Δ (Context.checks N p s log (frame w k) (contextAt A j) xs cs))
    (lt : Proof Δ (Internal.lower j (.unary .succ i)))
    (payload : Proof Δ (Travel.slot xs (.unary .succ i) x)) :
    Proof Δ (checked labels N p s log (frame w i) (neg (question A)) x
      (recovered A w i x cs)) :=
  recoverEarlier A labels (indexed rows (entrySlot A lt) payload)

def fromStack (A : F) (labels : Term n)
    (rows : Proof Δ (Context.checks N p s log (frame w k) (contextAt A j) (stackAt d b w j) cs))
    (lt : Proof Δ (Internal.lower j (.unary .succ i))) :
    Proof Δ (checked labels N p s log (frame w i) (neg (question A)) (recordAt d b w i)
      (recovered A w i (recordAt d b w i) cs)) :=
  readEarlier A labels rows lt (read d b w lt)

def answerFromStack (A : F)
    (h : Proof Δ (checked labels N p s log (frame w j) (question A) x c))
    (rows : Proof Δ (Context.checks N p s log (frame w j) (contextAt A j) (stackAt d b w j) cs))
    (history owner : Term n) :
    let i := lhs x
    let proof := rhs (rhs x)
    let denial := recordAt d b w i
    let arg := argument i proof denial
    let target := offerTree A w i proof denial (answer A w x c) (recovered A w i denial cs)
    Proof Δ (.conj (.eq (.ternary ReturnPlan.minimumReply N history
        (pair owner (push x (stackAt d b w j)))) (pair .zero (pair d arg)))
      (checked labels N p s log w (goal A) arg target)) :=
  respond A d b h (fromStack A labels rows) history owner

def offerFromStack (A : F) (t : Num)
    (h : Proof Δ (checked labels N p s log w (val (form (A.instN t))) x c))
    (rows : Proof Δ (Context.checks N p s log (frame w k)
      (contextAt A (.unary .succ (Truth.value w t)))
      (stackAt d b w (.unary .succ (Truth.value w t))) cs)) :
    let i := Truth.value w t
    let denial := recordAt d b w i
    let arg := argument i x denial
    let target := offerTree A w i x denial (NumericLift.rebuild A (frame w i) x c)
      (recovered A w i denial cs)
    Proof Δ (.conj (.eq (.ternary ReturnPlan.selectPlan (stackAt d b w (.unary .succ i)) i x)
        (pair d arg)) (checked labels N p s log w (goal A) arg target)) :=
  initialOffer A t d b h (fromStack A labels rows (withinSelf _))
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
