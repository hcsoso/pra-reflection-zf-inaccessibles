import TimeTravelZF.ArchiveEntries

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

namespace Ledger

def entry (u ctx xs a : Term n) := pair u (pair ctx (pair xs a))
def template : Formula 7 := frozen (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
theorem free : QuantifierFree template := .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))

def values (N p s u ctx xs a : Term n) : Fin 7 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases u (Fin.cases ctx
    (Fin.cases xs (Fin.cases a Fin.elim0))))))

theorem instantiate (N p s u ctx xs a : Term n) :
    template.subst (values N p s u ctx xs a) = frozen N p s u ctx xs a := by
  simp only [template,values,frozen,env,aligned,passes,bad,bundle,size,view,world,pair,fst,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 2 7 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let data : Program 2 := .proj 0
  let base : Program 2 := .proj 1
  .cons (L base) (.cons (L (R base)) (.cons (R (R base))
    (.cons (L data) (.cons (L (R data)) (.cons (L (R (R data))) (.cons (R (R (R data))) .nil))))))

def test : Program 2 := .comp (Test.code template) fields

def testEq (N p s u ctx xs a : Term n) :
    Proof Δ (.eq (.binary test (entry u ctx xs a) (world N p s))
      (.app (Test.code template) (values N p s u ctx xs a))) := by
  let ys : Fin 2 → Term n := Fin.cases (entry u ctx xs a) (Fin.cases (world N p s) Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) (entry u ctx xs a)) := .equation (.proj 0 ys)
  have base : Proof Δ (.eq (.app (.proj 1) ys) (world N p s)) := .equation (.proj 1 ys)
  have rest := (unaryComp .rightCode _ ys base).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have lists := (unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code template) (xs := argumentTerms ys fields)
    (ys := values N p s u ctx xs a) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys base).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys lists).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys lists).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i)))))))

def encode (h : Proof Δ (frozen N p s u ctx xs a)) :
    Proof Δ (Entries.valid test (world N p s) (entry u ctx xs a)) := by
  rw [← instantiate] at h
  exact (testEq _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

def decode (h : Proof Δ (Entries.valid test (world N p s) (entry u ctx xs a))) :
    Proof Δ (frozen N p s u ctx xs a) := by
  rw [← instantiate]
  exact (Test.correct _ free).take ((testEq _ _ _ _ _ _ _).symmEq.eqTrans h)

end Ledger

end TreeScan.Travel.Inputs.Archive

end TimeTravelZF.Aux.Replay.Numeric.Internal
