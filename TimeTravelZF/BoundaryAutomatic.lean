import TimeTravelZF.BoundaryLevel
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

namespace Target
open Script.Scan TreeScan TreeScan.Travel.Inputs.Archive
variable {d r x y j : Term n}

open Travel.Grid
def flatFormula (d : Term n) :=
  Formula.eq (.binary (Travel.Inputs.check (Entries.step levelTest)) (.unary Lists.size d)
    (pair d .zero)) .zero

def neOne {u : Term n} (e : Proof Δ (.eq u .zero)) : Proof Δ (Formula.eq u .one).neg :=
  .impIntro (.impElim (.succNotZero .zero) ((Proof.symmEq assumeEq).eqTrans (PRA.under _ e)))

def noAutoAt (ok : Proof Δ (flat d)) (r x : Term n) :
    Proof Δ (passes (Machine.autoTest 0) x (pair d r)).neg := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases (pair d r) Fin.elim0)
  have u : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have v : Proof Δ (.eq (.app (.proj 1) xs) (pair d r)) := .equation (.proj 1 xs)
  have i := unaryComp .leftCode _ xs u
  have j := unaryComp .rightCode _ xs u
  have a := (binaryComp (Machine.level 0) _ _ xs v i).eqTrans (levelEq ok r _)
  have b := (binaryComp (Machine.level 0) _ _ xs v j).eqTrans (levelEq ok r _)
  have z := numeralEquation (Δ := Δ) xs 0
  have cmp := (binaryComp .sub _ _ xs b a).eqTrans (zeroSub _)
  have bound := (binaryComp .sub _ _ xs z i).eqTrans (zeroSub _)
  have neg := neOne (takeZero _ (constNat 2 0) (constNat 2 1) xs cmp z)
  have neg' := neOne (takeZero _ (constNat 2 0) (constNat 2 1) xs bound z)
  apply neOne
  exact Orient.selectNo neg (Orient.selectNo neg' z)

def emptyFilter (f : Program 2) (p : Term n) :
    Proof Δ (.eq (chosen f .zero p) .zero) :=
  (foldNil (.zero 1) (selectStep f) p).eqTrans (.equation (.zero _))

def autoLaw : Travel.Law where
  claim g d r := .imp (flatFormula d) (.eq (chosen (Machine.autoTest 0) g (pair d r)) .zero)
  free _ _ _ := .imp (.eq _ _) (.eq _ _)
  subst := by
    intros
    simp only [flatFormula,chosen,pair,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def autoRules : autoLaw.Rules where
  nil d r := .impIntro (emptyFilter _ _)
  cons := by
    intro k Γ x g d r ih
    have ok : Proof (flatFormula d :: Γ) (flat d) := assumeEq
    exact .impIntro ((Travel.Grid.skip (noAutoAt ok r x) g).eqTrans
      (.impElim (PRA.under _ ih) ok))

def noAuto (ok : Proof Δ (flat d)) (r : Term n) :
    Proof Δ (.eq (.unary (Machine.automatic 0) (pair d r)) .zero) := by
  let xs : Fin 1 → Term n := Fin.cases (pair d r) Fin.elim0
  have e := binaryComp (Δ := Δ) (Diagram.select (Machine.autoTest 0)) (Machine.width 0)
    (.proj 0) xs (.refl _) (.equation (.proj 0 xs))
  exact (e.eqTrans (selectEq _ _ _)).eqTrans (.impElim (autoLaw.prove autoRules _ d r) ok)

def regionAt (ok : Proof Δ (flat d)) (r i : Term n) :
    Proof Δ (passes (Machine.regionTest 0) i (pair (pair d r) .zero)) := by
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (pair (pair d r) .zero) Fin.elim0)
  have u : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have v : Proof Δ (.eq (.app (.proj 1) xs) (pair (pair d r) .zero)) := .equation (.proj 1 xs)
  have a := (binaryComp (Machine.level 0) _ _ xs (left v) u).eqTrans (levelEq ok r i)
  have test := (binaryComp .sub _ _ xs a (right v)).eqTrans (zeroSub _)
  exact takeZero _ _ _ xs test (numeralEquation xs 1)

def regionLaw : Travel.Law where
  claim g d r := .imp (flatFormula d) (.eq (chosen (Machine.regionTest 0) g (pair (pair d r) .zero)) g)
  free _ _ _ := .imp (.eq _ _) (.eq _ _)
  subst := by
    intros
    simp only [flatFormula,chosen,pair,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def regionRules : regionLaw.Rules where
  nil d r := .impIntro (emptyFilter _ _)
  cons := by
    intro k Γ x g d r ih
    have ok : Proof (flatFormula d :: Γ) (flat d) := assumeEq
    exact .impIntro ((Travel.Grid.take (regionAt ok r x) g).eqTrans
      (mapTwo .nodeCode (.refl _) (.impElim (PRA.under _ ih) ok)))

def regionEq (ok : Proof Δ (flat d)) (r : Term n) :
    Proof Δ (.eq (.binary (Machine.region 0) (pair d r) .zero) (indices (.unary Lists.size d))) := by
  let xs : Fin 2 → Term n := Fin.cases (pair d r) (Fin.cases .zero Fin.elim0)
  have w := (unaryComp (Δ := Δ) (Machine.width 0) (.proj 0) xs (.equation (.proj 0 xs))).eqTrans
    (widthEq d r)
  have e := binaryComp (Lists.selectBy (Machine.regionTest 0)) _ .pairCode xs
    (unaryComp Lists.indices _ xs w) (.refl _)
  exact e.eqTrans (.impElim (regionLaw.prove regionRules _ d r) ok)
end Target

end TimeTravelZF.Inaccessible.Deduction
