import TimeTravelZF.LinkCertPages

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
def condition (N p s log vault k u ctx xs : Term n) :=
  Formula.conj (Travel.slot vault k (Env.get vault k))
    (covers (world N p (view s u)) (scope log) ctx xs (Env.get vault k))

def template : Formula 9 :=
  condition (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)
theorem free : QuantifierFree template :=
  .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))

def values (N p s log vault k u ctx xs : Term n) : Fin 9 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases vault
    (Fin.cases k (Fin.cases u (Fin.cases ctx (Fin.cases xs Fin.elim0))))))))

theorem inst (N p s log vault k u ctx xs : Term n) :
    template.subst (values N p s log vault k u ctx xs) = condition N p s log vault k u ctx xs := by
  simp only [template,values,condition,Travel.slot,Env.get,covers,world,view,fst,scope,aligned,
    size,passes,bad,bundle,pair,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_zero,
    Term.subst,Fin.cases_zero]
  rfl

def base (N p s log vault : Term n) := pair (world N p s) (pair log vault)
def fields : Arguments 2 9 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let data : Program 2 := .proj 0
  let config : Program 2 := .proj 1
  let env := L config
  let e := L (R (R (R data)))
  .cons (L env) (.cons (L (R env)) (.cons (R (R env))
    (.cons (L (R config)) (.cons (R (R config)) (.cons (L data) (.cons (L e)
      (.cons (L (R e)) (.cons (L (R (R e))) .nil))))))))

def inspect : Program 2 := .comp (Test.code template) fields

def equation (N p s log vault k orig ident u ctx xs a kids : Term n) :
    Proof Δ (.eq (.binary inspect (History.item k orig ident u ctx xs a kids) (base N p s log vault))
      (.app (Test.code template) (values N p s log vault k u ctx xs))) := by
  let row := History.item k orig ident u ctx xs a kids
  let config := base N p s log vault
  let ys : Fin 2 → Term n := Fin.cases row (Fin.cases config Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) row) := .equation (.proj 0 ys)
  have params : Proof Δ (.eq (.app (.proj 1) ys) config) := .equation (.proj 1 ys)
  have env := (unaryComp .leftCode _ ys params).eqTrans (pairFields.left _ _)
  have ps := (unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _)
  have logs := (unaryComp .rightCode _ ys params).eqTrans (pairFields.right _ _)
  have rest := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys mid).eqTrans (pairFields.right _ _)
  have entry := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ ys entry).eqTrans (pairFields.right _ _)
  have lists := (unaryComp .rightCode _ ys body).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code template) (xs := argumentTerms ys fields)
    (ys := values N p s log vault k u ctx xs) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys env).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys ps).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys ps).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys logs).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys logs).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys entry).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys body).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys lists).eqTrans (pairFields.left _ _))
      (fun i => Fin.elim0 i)))))))))

def encode (orig ident a kids : Term n) (h : Proof Δ (condition N p s log vault k u ctx xs)) :
    Proof Δ (Entries.valid inspect (base N p s log vault) (History.item k orig ident u ctx xs a kids)) := by
  rw [← inst] at h
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

def decode (h : Proof Δ (Entries.valid inspect (base N p s log vault)
    (History.item k orig ident u ctx xs a kids))) :
    Proof Δ (condition N p s log vault k u ctx xs) := by
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans h)
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
