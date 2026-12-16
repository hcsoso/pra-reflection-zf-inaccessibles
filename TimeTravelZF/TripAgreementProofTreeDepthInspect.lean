import TimeTravelZF.TripAgreementProofTreeDepthAtomic
import TimeTravelZF.TripAgreementProofTreeBuild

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

namespace Inspect

def check (s f x i j : Term n) :=
  Formula.conj (Atomic.safe s f x)
    (.conj (.imp (.eq (hd f) (.numeral 9)) (.conj (.eq i .one) (.eq j .one)))
      (.conj (.imp (.eq (hd f) (.numeral 10)) (.eq i .one))
        (.imp (.eq (hd f) (.numeral 11)) (.eq i .one))))

def schema : Formula 5 := check (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

def vals (s f x i j : Term n) : Fin 5 → Term n :=
  Fin.cases s (Fin.cases f (Fin.cases x (Fin.cases i (Fin.cases j Fin.elim0))))

set_option maxHeartbeats 800000 in
theorem inst (s f x i j : Term n) :
    schema.subst (vals s f x i j) = check s f x i j := by
  simp only [schema, vals, check, Atomic.safe, Bank.safe, Bank.base, Bank.top, Bank.owner,
    Bank.above, boundedEdge, Travel.slot, Anchor.point, Multi.row, Multi.triple, push,
    Row.slots, Env.live, Env.peak, validAt, count, size, dots, Birth.below, diagram, mem,
    Internal.lower, tagTerm, fst, snd, hd, tl, pair, Formula.subst, Term.subst_one,
    Term.subst_binary, Term.subst_unary, Term.numeral, Term.subst_zero, Term.subst, Fin.cases_zero]
  rfl

def fields : Arguments 3 5 :=
  let i : Program 3 := .proj 0
  let h := tagP i
  let get := fun (a : Program 1) => readTable.apply₃ i (.proj 1) (a.apply₁ (bodyP i))
  .cons (.proj 2) (.cons (leftCode.apply₁ h) (.cons (leftCode.apply₁ (rightCode.apply₁ h))
    (.cons (get leftCode) (.cons (get rightCode) .nil))))

def step : Program 3 := .comp (Test.code schema) fields
def value (s c : Term n) := Term.binary (paramCourse step) c s
def ok (s c : Term n) := Formula.eq (value s c) .one

def equation (s f x y z a b : Term n) :
    Proof Δ (.eq (value s (node (header f x y z) a b))
      (.app (Test.code schema) (vals s f x (value s a) (value s b)))) := by
  let h := header f x y z
  let i := node h a b
  let ys := input i (.binary (paramTable step) i s) s
  have data : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have env : Proof Δ (.eq (.app (.proj 2) ys) s) := .equation (.proj 2 ys)
  have head := (firstEq data).eqTrans (headEq _ _)
  have rest := (unaryComp .rightCode _ ys head).eqTrans (pairFields.right _ _)
  have kids := (moreEq data).eqTrans (tailEq _ _)
  have A := (unaryComp .leftCode _ ys kids).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys kids).eqTrans (pairFields.right _ _)
  have ca := (ternaryComp .readTable _ (.proj 1) _ ys data (.equation (.proj 1 ys)) A).eqTrans
    (paramRead step s (leftSmaller h a b))
  have cb := (ternaryComp .readTable _ (.proj 1) _ ys data (.equation (.proj 1 ys)) B).eqTrans
    (paramRead step s (rightSmaller h a b))
  refine (courseEquation step i s).eqTrans ?_
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := vals s f x (value s a) (value s b)) (.equation (.comp _ fields ys)) ?_
  exact consEq env (consEq ((unaryComp .leftCode _ ys head).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
      (consEq ca (consEq cb (fun j => Fin.elim0 j)))))

def read (tree : Proof Δ (valid N p s log y f x c)) (guard : Proof Δ (ok s c)) :
    Proof Δ (check s f x (value s (lhs c)) (value s (rhs c))) := by
  have e := (mapTwo (paramCourse step) (Proof.conjLeft tree).symmEq (.refl s)).eqTrans guard
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _).symmEq.eqTrans e)

def make (y z : Term n) (h : Proof Δ (check s f x (value s a) (value s b))) :
    Proof Δ (ok s (node (header f x y z) a b)) := by
  rw [← inst] at h
  exact (equation _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)
end Inspect
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
