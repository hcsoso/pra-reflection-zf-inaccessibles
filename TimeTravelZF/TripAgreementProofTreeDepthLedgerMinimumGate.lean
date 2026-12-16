import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumCases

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

namespace Minimum.Gate

/-- The saved context names the entire sequence of tests. Only the
leading numerical parameter is needed to reconstruct those names. -/
def matchesRow (A : F) (f w ctx : Term n) :=
  let ns := Env.nums w
  Formula.conj (.eq f (question A)) (.conj (.eq (fst w) (.numeral 2))
    (.conj (.eq ns (push (hd ns) (tl ns))) (.eq ctx (contextAt A (hd ns)))))

def schema (A : F) : Formula 3 := matchesRow A (.var 0) (.var 1) (.var 2)
def values (f w ctx : Term n) : Fin 3 → Term n := Fin.cases f (Fin.cases w (Fin.cases ctx Fin.elim0))

theorem free (A : F) : QuantifierFree (schema A) := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

theorem subst (A : F) (f w ctx : Term n) :
    (schema A).subst (values f w ctx) = matchesRow A f w ctx := by
  simp only [schema,matchesRow,values,question,tagTerm,Env.nums,hd,tl,contextAt,receiver,
    parameters,rest,mapped,indices,neg,push,Term.numeral,val,pair,fst,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 1 3 :=
  let L := fun x : Program 1 => leftCode.apply₁ x
  let R := fun x : Program 1 => rightCode.apply₁ x
  let rest := R (.proj 0)
  let mid := R rest
  let frame := R (R (R (R (L mid))))
  let ctx := L (R (L (R mid)))
  .cons (L rest) (.cons frame (.cons ctx .nil))

def code (A : F) : Program 1 := .comp (Test.code (schema A)) fields

def equation (A : F) (k f j v pc l w u ctx xs ann refs : Term n) :
    let row := Mixed.item k f j v pc l w u ctx xs ann refs
    Proof Δ (.eq (.unary (code A) row) (.app (Test.code (schema A)) (values f w ctx))) := by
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
  refine Proof.replaceArgs (f := Test.code (schema A)) (xs := argumentTerms ys fields)
    (ys := values f w ctx) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys p3).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys body).eqTrans (pairFields.left _ _)) (fun i => Fin.elim0 i)))

def read (A : F) (h : Proof Δ (.eq (.unary (code A)
    (Mixed.item k f j v pc l w u ctx xs ann refs)) .one)) :
    Proof Δ (matchesRow A f w ctx) := by
  rw [← subst]
  exact (Test.correct _ (free A)).take ((equation A _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans h)

def issue (A : F) (w j : Term n) :
    Proof Δ (matchesRow A (question A) (savedFrame j w) (contextAt A j)) := by
  have nums := Proof.conjRight (Env.unpack (Proof.refl (Δ := Δ) (savedFrame j w)))
  have first := (mapOne .leftCode (mapOne .pred nums)).eqTrans (headEq _ _)
  have tail := (mapOne .rightCode (mapOne .pred nums)).eqTrans (tailEq _ _)
  exact .conjIntro (.refl _) (.conjIntro (pairFields.left _ _)
    (.conjIntro (nums.eqTrans (mapTwo .nodeCode first tail).symmEq)
      (mapTwo .nodeCode (.refl _) (mapTwo (Lists.transform entryCode)
        (mapOne Lists.indices first.symmEq) (.refl _)))))

def accepts (A : F) : Build.Accepts (code A) A := by
  intro m Γ N b d w j log ann refs
  have h := issue (Δ := Γ) A w j
  rw [← subst] at h
  exact (equation A _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free A)).give h)

end Minimum.Gate

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
