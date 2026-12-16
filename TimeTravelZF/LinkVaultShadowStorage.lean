import TimeTravelZF.LinkVaultShadowLift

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
namespace Shadow
variable {q e : Term n}
namespace Storage
variable {zs shelf : Term n}
def frozen (ident : Term n) := snd (snd (snd (snd ident)))
def condition (vault shelf k ident ctx : Term n) :=
  Formula.conj (Travel.slot vault k (Env.get vault k))
    (.conj (Travel.slot shelf k (Env.get shelf k))
      (covers (frozen ident) ctx (Env.get vault k) (Env.get shelf k)))
def template : Formula 5 := condition (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
theorem simple : QuantifierFree template := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

theorem subst (vault shelf k ident ctx : Term n) :
    template.subst (Links.values vault shelf k ident ctx) = condition vault shelf k ident ctx := by
  simp only [template,Links.values,condition,Travel.slot,Env.get,covers,frozen,snd,aligned,
    size,passes,bad,bundle,pair,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_zero,
    Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 2 5 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let data : Program 2 := .proj 0
  let config : Program 2 := .proj 1
  let mid := R (R data)
  .cons (L config) (.cons (R config) (.cons (L data)
    (.cons (L mid) (.cons (L (R (L (R mid)))) .nil))))
def inspect : Program 2 := .comp (Test.code template) fields

def equation (vault shelf k orig ident u ctx xs a refs : Term n) :
    Proof Δ (.eq (.binary inspect (History.item k orig ident u ctx xs a refs) (pair vault shelf))
      (.app (Test.code template) (Links.values vault shelf k ident ctx))) := by
  let item := History.item k orig ident u ctx xs a refs
  let ys : Fin 2 → Term n := Fin.cases item (Fin.cases (pair vault shelf) Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) item) := .equation (.proj 0 ys)
  have params : Proof Δ (.eq (.app (.proj 1) ys) (pair vault shelf)) := .equation (.proj 1 ys)
  have rest := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys mid).eqTrans (pairFields.right _ _)
  have entry := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ ys entry).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code template) (xs := argumentTerms ys fields)
    (ys := Links.values vault shelf k ident ctx) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys params).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys params).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys mid).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys body).eqTrans (pairFields.left _ _))
      (fun i => Fin.elim0 i)))))

def encode (orig u xs a refs : Term n) (ok : Proof Δ (condition vault shelf k ident ctx)) :
    Proof Δ (Entries.valid inspect (pair vault shelf) (History.item k orig ident u ctx xs a refs)) := by
  rw [← subst] at ok
  exact (equation _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ simple).give ok)

def decode (ok : Proof Δ (Entries.valid inspect (pair vault shelf)
    (History.item k orig ident u ctx xs a refs))) : Proof Δ (condition vault shelf k ident ctx) := by
  rw [← subst]
  exact (Test.correct _ simple).take ((equation _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans ok)
end Storage
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
