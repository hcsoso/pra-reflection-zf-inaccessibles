import TimeTravelZF.LinkScope

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace History
def condition (book log k u ctx xs a kids : Term n) :=
  Formula.conj (Travel.slot book k (Ledger.entry u ctx xs a)) (linked log k ctx a kids)

def template : Formula 8 :=
  condition (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
theorem free : QuantifierFree template :=
  .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))

def values (book log k u ctx xs a kids : Term n) : Fin 8 → Term n :=
  Fin.cases book (Fin.cases log (Fin.cases k (Fin.cases u (Fin.cases ctx
    (Fin.cases xs (Fin.cases a (Fin.cases kids Fin.elim0)))))))

theorem instantiate (book log k u ctx xs a kids : Term n) :
    template.subst (values book log k u ctx xs a kids) = condition book log k u ctx xs a kids := by
  simp only [template,values,condition,Travel.slot,Ledger.entry,linked,aligned,size,passes,bad,bundle,
    pair,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 2 8 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let data : Program 2 := .proj 0
  let base : Program 2 := .proj 1
  let info := R (R (R data))
  let e := L info
  .cons (L base) (.cons (R base) (.cons (L data) (.cons (L e) (.cons (L (R e))
    (.cons (L (R (R e))) (.cons (R (R (R e))) (.cons (R info) .nil)))))))

def inspect : Program 2 := .comp (Test.code template) fields
def item (k orig ident u ctx xs a kids : Term n) :=
  record k orig ident (Ledger.entry u ctx xs a) kids

def equation (book log k orig ident u ctx xs a kids : Term n) :
    Proof Δ (.eq (.binary inspect (item k orig ident u ctx xs a kids) (pair book log))
      (.app (Test.code template) (values book log k u ctx xs a kids))) := by
  let row := item k orig ident u ctx xs a kids
  let ys : Fin 2 → Term n := Fin.cases row (Fin.cases (pair book log) Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) row) := .equation (.proj 0 ys)
  have base : Proof Δ (.eq (.app (.proj 1) ys) (pair book log)) := .equation (.proj 1 ys)
  have rest := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys mid).eqTrans (pairFields.right _ _)
  have entry := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ ys entry).eqTrans (pairFields.right _ _)
  have lists := (unaryComp .rightCode _ ys body).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code template) (xs := argumentTerms ys fields)
    (ys := values book log k u ctx xs a kids) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys base).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys base).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys entry).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys body).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys lists).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys lists).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i))))))))

def encode (orig ident : Term n) (h : Proof Δ (condition book log k u ctx xs a kids)) :
    Proof Δ (Entries.valid inspect (pair book log) (item k orig ident u ctx xs a kids)) := by
  rw [← instantiate] at h
  exact (equation _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

variable {ident : Term n}

def decode (h : Proof Δ (Entries.valid inspect (pair book log) (item k orig ident u ctx xs a kids))) :
    Proof Δ (condition book log k u ctx xs a kids) := by
  rw [← instantiate]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans h)
end History

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
