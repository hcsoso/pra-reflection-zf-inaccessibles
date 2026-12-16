import TimeTravelZF.LinkVaultGuard

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
def template : Formula 4 := live (.var 0) (.var 1) (.var 2) (.var 3)
theorem quantifierFree : QuantifierFree template := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

def values (w ctx a refs : Term n) : Fin 4 → Term n :=
  Fin.cases w (Fin.cases ctx (Fin.cases a (Fin.cases refs Fin.elim0)))

theorem subst (w ctx a refs : Term n) :
    template.subst (values w ctx a refs) = live w ctx a refs := by
  simp only [template,values,live,Library.Eval.sound,aligned,size,passes,bad,bundle,
    pair,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 2 4 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let data : Program 2 := .proj 0
  let key := L (R (R data))
  let info := R (R (R data))
  let e := L info
  .cons (R (R (R (R key)))) (.cons (L (R e)) (.cons (R (R (R e))) (.cons (R info) .nil)))

def inspect : Program 2 := .comp (Test.code template) fields
def saved (log : Term n) := Entries.allAt inspect log .zero

def equation (k orig j v pc l w u ctx xs a refs : Term n) :
    Proof Δ (.eq (.binary inspect (History.item k orig (site j v pc l w) u ctx xs a refs) .zero)
      (.app (Test.code template) (values w ctx a refs))) := by
  let row := History.item k orig (site j v pc l w) u ctx xs a refs
  let ys : Fin 2 → Term n := Fin.cases row (Fin.cases .zero Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) row) := .equation (.proj 0 ys)
  have rest := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have key := (unaryComp .leftCode _ ys mid).eqTrans (pairFields.left _ _)
  have k1 := (unaryComp .rightCode _ ys key).eqTrans (pairFields.right _ _)
  have k2 := (unaryComp .rightCode _ ys k1).eqTrans (pairFields.right _ _)
  have k3 := (unaryComp .rightCode _ ys k2).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys mid).eqTrans (pairFields.right _ _)
  have entry := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ ys entry).eqTrans (pairFields.right _ _)
  have lists := (unaryComp .rightCode _ ys body).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code template) (xs := argumentTerms ys fields)
    (ys := values w ctx a refs) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .rightCode _ ys k3).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys body).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys lists).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i))))

def store (N s g f pc xs l : Term n) (old : Proof Δ (saved log))
    (ok : Proof Δ (live w ctx a refs)) :
    Proof Δ (saved (add N s g f ctx pc w xs l a refs log)) := by
  rw [← subst] at ok
  exact Entries.append old ((equation _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    ((Test.correct _ quantifierFree).give ok))

def fetch (old : Proof Δ (saved log)) (hit : Proof Δ (pointsTo log k f t r)) :
    Proof Δ (live (Annotation.frame t) (context r) (notes r) (children r)) := by
  have e := Entries.get old (Proof.conjLeft (Proof.conjRight hit))
  rw [← subst]
  exact (Test.correct _ quantifierFree).take
    ((equation _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans e)
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
