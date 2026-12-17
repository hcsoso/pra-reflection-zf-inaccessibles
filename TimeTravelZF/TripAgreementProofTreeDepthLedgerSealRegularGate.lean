import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularRestore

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

namespace Seal.Regular
open TriggerDraw

def question : Term n := val (form (Aux.rawOverlap 0 1))
def depsCtx : Term n := push (neg (val (form (Aux.minimal 0)))) (push (val (form (.mem 1 0))) .zero)

namespace Gate

def firstRep (w : Term n) := hd (Env.obj w)
def secondRep (w : Term n) := hd (tl (Env.obj w))
def matchesRow (f w ctx u v : Term n) :=
  Formula.conj (.eq f question) (.conj (.eq w (Regular.frame (firstRep w) (secondRep w)))
    (.conj (.eq ctx depsCtx) (Regular.key u v (secondRep w))))

def schema : Formula 5 := matchesRow (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
def values (f w ctx u v : Term n) : Fin 5 → Term n :=
  Fin.cases f (Fin.cases w (Fin.cases ctx (Fin.cases u (Fin.cases v Fin.elim0))))

theorem free : QuantifierFree schema :=
  .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))

theorem subst (f w ctx u v : Term n) :
    schema.subst (values f w ctx u v) = matchesRow f w ctx u v := by
  simp only [schema,matchesRow,values,question,depsCtx,firstRep,secondRep,Regular.frame,Regular.key,
    Env.obj,Env.packed,hd,tl,neg,push,Term.numeral,val,pair,fst,snd,credit,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 1 5 :=
  let L := fun x : Program 1 => leftCode.apply₁ x
  let R := fun x : Program 1 => rightCode.apply₁ x
  let rest := R (.proj 0)
  let mid := R rest
  let frame := R (R (R (R (L mid))))
  let ctx := L (R (L (R mid)))
  let page := L (L (R mid))
  let pivot := L (R (L mid))
  .cons (L rest) (.cons frame (.cons ctx (.cons page (.cons pivot .nil))))

def code : Program 1 := .comp (Test.code schema) fields

def equation (k f j v pc l w u ctx xs ann refs : Term n) :
    let row := Mixed.item k f j v pc l w u ctx xs ann refs
    Proof Δ (.eq (.unary code row) (.app (Test.code schema) (values f w ctx u v))) := by
  let row := Mixed.item k f j v pc l w u ctx xs ann refs
  let ys : Fin 1 → Term n := Fin.cases row Fin.elim0
  have data : Proof Δ (.eq (.app (.proj 0) ys) row) := .equation (.proj 0 ys)
  have rest := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys mid).eqTrans (pairFields.right _ _)
  have entry := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ ys entry).eqTrans (pairFields.right _ _)
  have id := (unaryComp .leftCode _ ys mid).eqTrans (pairFields.left _ _)
  have p1 := (unaryComp .rightCode _ ys id).eqTrans (pairFields.right _ _)
  have p2 := (unaryComp .rightCode _ ys p1).eqTrans (pairFields.right _ _)
  have p3 := (unaryComp .rightCode _ ys p2).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := values f w ctx u v) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys p3).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys body).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys entry).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys p1).eqTrans (pairFields.left _ _)) (fun i => Fin.elim0 i)))))

def read (h : Proof Δ (.eq (.unary code
    (Mixed.item k f j v pc l w u ctx xs ann refs)) .one)) :
    Proof Δ (matchesRow f w ctx u v) := by
  rw [← subst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans h)


def write (k j pc l xs ann refs : Term n) (h : Proof Δ (matchesRow f w ctx u v)) :
    Proof Δ (.eq (.unary code (Mixed.item k f j v pc l w u ctx xs ann refs)) .one) := by
  rw [← subst] at h
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

end Gate

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
