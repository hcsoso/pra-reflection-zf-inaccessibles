import TimeTravelZF.TripAgreementProofTreeDepthLedgerFree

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
open Cert.Vault.Correspondence (agreement)

def checked (labels N p s log y f x c : Term n) :=
  Formula.conj (valid N p s log y f x c)
    (.conj (Inspect.ok s c) (.conj (Deep.ok c) (TreeCheck.ok labels s c)))

def inverse (A : F) (σ : Nat → Num) (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v (val (form (A.substN σ))) (val (form A))))
    (h : Proof Δ (checked labels N p s log y (val (form (A.substN σ))) x c)) :
    Proof Δ (checked labels N p s log v (val (form A)) x (NumericLift.rebuild A v x c)) := by
  have src := Proof.conjLeft h
  have dst := NumericLift.inverseCorrect A σ e link src
  have same := Signature.reverse (Signature.numbers (Δ := Δ) A σ)
  have r := Slots.numbers (Δ := Δ) (labels := labels) (N := N) (p := p) (s := s) (log := log)
    (x := x) (c := c) A σ Signed.Term.var e
  rw [subN_id] at r
  exact .conjIntro dst (.conjIntro (Inspect.rebuildAt A src (.conjLeft (.conjRight h)) same)
    (.conjIntro (Deep.rebuild src dst same link (.conjLeft (.conjRight (.conjRight h))))
      (r link src (.conjRight (.conjRight (.conjRight h))))))

def frame (w j : Term n) := Env.extended true w j

def removeBound (A : F) (w i j : Term n) :
    Proof Δ (agreement (frame (frame w j) i) (frame w i)
      (val (form (A.substN (Aux.under nextVar)))) (val (form A))) :=
  (Library.Partial.Walk.codeEq _ _).eqTrans
    ((Library.Partial.Walk.openBoth (A := A.substN (Aux.under nextVar)) (B := A)
      i (Library.Partial.numberLift w j (.exN A))).eqTrans (Library.Partial.Walk.codeEq _ _).symmEq)

def ltPair (h : Proof Δ (Truth.holds (frame (frame w j) i)
    (val (form (.lt (.var 0) (.var 1)))))) :
    Proof Δ (Internal.lower j (.unary .succ i)) := by
  have left := (Library.Eval.frameEq (Δ := Δ) (frame (frame w j) i) (.var 0)).eqTrans
    (Library.Eval.readHead _ _)
  have right := (Library.Eval.frameEq (Δ := Δ) (frame (frame w j) i) (.var 1)).eqTrans
    ((Library.Eval.readNext (frame w j) i 0).eqTrans (Library.Eval.readHead _ _))
  exact replaceBound right (mapOne .succ left)
    (Truth.readLt (Truth.change (Truth.closeLt _ (.var 0) (.var 1)) h))

def lowerBody (A : F) := F.conj (.lt (.var 0) (.var 1)) (A.substN (Aux.under nextVar))

def question (A : F) : Term n := tagTerm 11 (val (form (lowerBody A)))

def answer (A : F) (w x c : Term n) :=
  NumericLift.rebuild A (frame w (lhs x)) (rhs (rhs x)) (rhs (lhs c))

/-- Keep the positive evidence and remove the intervening old bound slot.
The strict comparison comes from the left child of the very same reply. -/
def descend (A : F)
    (h : Proof Δ (checked labels N p s log (frame w j) (question A) x c)) :
    Proof Δ (.conj (Internal.lower j (.unary .succ (lhs x)))
      (checked labels N p s log (frame w (lhs x)) (val (form A)) (rhs (rhs x)) (answer A w x c))) := by
  have src := Proof.conjLeft h
  have d := Proof.conjRight h
  have pair := Proof.conjRight (ProofTree.number src)
  have e := NumericLift.pairEq (Δ := Δ) (.lt (.var 0) (.var 1)) (A.substN (Aux.under nextVar))
  have tree := relabel (.refl _) e (.refl _) pair
  have kids := Proof.conjRight (ProofTree.split tree)
  have l := relabel (.refl _) (pairFields.left _ _) (.refl _) (Proof.conjLeft kids)
  have r := relabel (.refl _) (pairFields.right _ _) (.refl _) (Proof.conjRight kids)
  have safe := Inspect.split tree (Inspect.unpackNumber src (Proof.conjLeft d))
  have deep := Deep.split tree (Deep.unpackNumber src (Proof.conjLeft (Proof.conjRight d)))
  have seen := TreeCheck.split tree (TreeCheck.unpackNumber src (Proof.conjRight (Proof.conjRight d)))
  have strict := ltPair (w := w) (j := j) (i := lhs x)
    (Proof.conjLeft (Proof.conjLeft (Deep.read l (Proof.conjLeft deep))))
  exact .conjIntro strict (inverse A (Aux.under nextVar)
    (NumericLift.extendObjects true (lhs x) (.conjLeft (Env.extendEq true w j)))
    (removeBound A w (lhs x) j)
    (.conjIntro r (.conjIntro (.conjRight safe) (.conjIntro (.conjRight deep) (.conjRight seen)))))
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
