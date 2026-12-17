import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealTracePayload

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


namespace Seal.Geometry

def needed (labels s i j x : Term n) :=
  Member.needed (flagAt s j) (nameAt labels s j) (TraceOrder.valid s i (Row.chain x))

def entry (labels s y f x : Term n) :=
  Formula.conj (.imp (.eq (hd f) .one)
    (needed labels s (Facts.pt y (lhs f)) (Facts.pt y (rhs f)) x))
    (.conj (.imp (.eq (hd f) (.numeral 4)) (boundedEdge s (Bank.top x) (Facts.pt y (tl f))))
      (.imp (.eq (hd f) (.numeral 5)) (TraceOrder.valid s (Facts.pt y (rhs f)) x)))

def check (labels s y f x i j : Term n) :=
  Formula.conj (entry labels s y f x)
    (.conj (.imp (.eq (hd f) (.numeral 9)) (.conj (.eq i .one) (.eq j .one)))
      (.conj (.imp (.eq (hd f) (.numeral 10)) (.eq i .one))
        (.imp (.eq (hd f) (.numeral 11)) (.eq i .one))))

def schema : Formula 7 := check (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
set_option maxHeartbeats 2000000 in
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

def vals (labels s y f x i j : Term n) : Fin 7 → Term n :=
  Fin.cases labels (Fin.cases s (Fin.cases y (Fin.cases f (Fin.cases x
    (Fin.cases i (Fin.cases j Fin.elim0))))))

set_option maxHeartbeats 2400000 in
theorem inst (labels s y f x i j : Term n) :
    schema.subst (vals labels s y f x i j) = check labels s y f x i j := by
  simp only [schema,vals,check,entry,needed,Member.needed,Facts.pt,TraceOrder.valid,TraceOrder.height,
    Steps.valid,Steps.config,Chain.base,Bank.top,Row.chain,Row.tail,flagAt,timeAt,nameAt,point,
    boundedEdge,boundedSame,Travel.graph,Birth.below,diagram,mem,count,dots,Travel.stamp,
    Env.obj,Env.get,Inputs.passes,Inputs.bad,Internal.lower,
    size,tagTerm,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.numeral,Term.subst_zero,Term.subst_one,Term.subst,Fin.cases_zero]
  all_goals rfl

def fields : Arguments 3 7 :=
  let i : Program 3 := .proj 0
  let h := tagP i
  let get := fun (a : Program 1) => readTable.apply₃ i (.proj 1) (a.apply₁ (bodyP i))
  .cons (leftCode.apply₁ (.proj 2)) (.cons (rightCode.apply₁ (.proj 2)) (.cons (leftCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ h))) (.cons (leftCode.apply₁ h) (.cons (leftCode.apply₁ (rightCode.apply₁ h))
    (.cons (get leftCode) (.cons (get rightCode) .nil))))))

def step : Program 3 := .comp (Test.code schema) fields
def value (labels s c : Term n) := Term.binary (paramCourse step) c (pair labels s)
def ok (labels s c : Term n) := Formula.eq (value labels s c) .one

def equation (labels s f x y z a b : Term n) :
    Proof Δ (.eq (value labels s (node (header f x y z) a b))
      (.app (Test.code schema) (vals labels s y f x (value labels s a) (value labels s b)))) := by
  let h := header f x y z
  let i := node h a b
  let ys := input i (.binary (paramTable step) i (pair labels s)) (pair labels s)
  have data : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have head := (firstEq data).eqTrans (headEq _ _)
  have rest := (unaryComp .rightCode _ ys head).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have frame := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have kids := (moreEq data).eqTrans (tailEq _ _)
  have A := (unaryComp .leftCode _ ys kids).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys kids).eqTrans (pairFields.right _ _)
  have ca := (ternaryComp .readTable _ (.proj 1) _ ys data (.equation (.proj 1 ys)) A).eqTrans
    (paramRead step (pair labels s) (leftSmaller h a b))
  have cb := (ternaryComp .readTable _ (.proj 1) _ ys data (.equation (.proj 1 ys)) B).eqTrans
    (paramRead step (pair labels s) (rightSmaller h a b))
  refine (courseEquation step i (pair labels s)).eqTrans ?_
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := vals labels s y f x (value labels s a) (value labels s b)) (.equation (.comp _ fields ys)) ?_
  have cfg : Proof Δ (.eq (.app (.proj 2) ys) (pair labels s)) := .equation (.proj 2 ys)
  have l := (unaryComp .leftCode _ ys cfg).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys cfg).eqTrans (pairFields.right _ _)
  exact consEq l (consEq r (consEq frame (consEq ((unaryComp .leftCode _ ys head).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
      (consEq ca (consEq cb (fun j => Fin.elim0 j)))))))

def read (tree : Proof Δ (valid N p s log y f x c)) (guard : Proof Δ (ok labels s c)) :
    Proof Δ (check labels s y f x (value labels s (lhs c)) (value labels s (rhs c))) := by
  have e := (mapTwo (paramCourse step) (Proof.conjLeft tree).symmEq (.refl (pair labels s))).eqTrans guard
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _ _).symmEq.eqTrans e)

def make (y z : Term n) (h : Proof Δ (check labels s y f x (value labels s a) (value labels s b))) :
    Proof Δ (ok labels s (node (header f x y z) a b)) := by
  rw [← inst] at h
  exact (equation _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)


end Seal.Geometry
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
