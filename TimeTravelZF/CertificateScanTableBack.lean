import TimeTravelZF.CertificateScanTableRows

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

def tailAt (room : Room slot) (f : Program 2) (i : Term n) :
    Procedure slot Δ (.eq (.unary tailP (.unary (table f) i))
      (.unary (table f) (.unary .pred i))) := by
  let A : Formula (n+1) := .eq (.unary tailP (.unary (table f) (.var 0)))
    (.unary (table f) (.unary .pred (.var 0)))
  have gt := room.wide
  have h : Procedure slot Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst,Fin.cases_zero]
      have r := (atValues (Δ := Δ) room .zero .zero .zero).conjRight.conjRight
      exact .chainEq gt (.small gt (.unary tailP (first f))) (.chainEq gt r.conjLeft
        (.symm gt (.chainEq gt (.unary gt (table f) r.conjRight.conjLeft) (.small gt (first f)))))
    · simp only [A,atSuccessor,Formula.subst,Term.subst_unary,Term.subst,Fin.cases_zero]
      refine .impIntro ?_
      exact .chainEq gt (.small gt (.unary tailP (next f _)))
        (.chainEq gt (atValues room _ _ .zero).conjLeft (.symm gt (.unary gt (table f)
          (atValues room _ .zero .zero).conjRight.conjRight.conjRight.conjRight.conjLeft)))
  simpa only [A,Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst,Fin.cases_zero]
    using Procedure.allElim i h

/-- Walking past the beginning of the table leaves the empty table. -/
def back (room : Room slot) (f : Program 2) (i d : Term n) :
    Procedure slot Δ (.eq (.binary (walk tailP) d (.unary (table f) i))
      (.unary (table f) (.binary .sub i d))) := by
  let A : Formula (n+1) := .eq (.binary (walk tailP) (.var 0) (.unary (table f) (rise i)))
    (.unary (table f) (.binary .sub (rise i) (.var 0)))
  have gt := room.wide
  have h : Procedure slot Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst_binary,
        dropRise,Term.subst,Fin.cases_zero]
      have r := (atValues (Δ := Δ) room i .zero (.unary (table f) i)).conjRight.conjRight.conjRight.conjRight.conjRight
      exact .chainEq gt r.conjLeft (.symm gt (.unary gt (table f) r.conjRight.conjRight.conjLeft))
    · simp only [A,atSuccessor,Formula.subst,Term.subst_unary,Term.subst_binary,
        stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro ?_
      exact .chainEq gt
        (atValues room (rise i) (.var 0) (.unary (table f) (rise i))).conjRight.conjRight.conjRight.conjRight.conjRight.conjRight.conjLeft
        (.chainEq gt (.unary gt tailP (.logical (.premise .zero)))
          (.chainEq gt (tailAt room f _) (.symm gt (.unary gt (table f)
            (atValues room (rise i) (.var 0) .zero).conjRight.conjRight.conjRight.conjRight.conjRight.conjRight.conjRight.conjRight.conjLeft))))
  simpa only [A,Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst_binary,
    dropRise,Term.subst,Fin.cases_zero] using Procedure.allElim d h

def earlier (i j : Term n) :=
  Formula.eq (.binary .sub i (.binary .sub i (.unary .succ j))) (.unary .succ j)

def read (room : Room slot) (f : Program 2) (h : Procedure slot Δ (earlier i j)) :
    Procedure slot Δ (.eq (.ternary .readTable i (.unary (table f) i) j) (.unary (course f) j)) := by
  have gt := room.wide
  have e := (atValues (Δ := Δ) room i j (.unary (table f) i)).conjRight.conjRight.conjRight.conjRight.conjRight.conjRight.conjRight.conjRight.conjRight
  have walkEq := Procedure.chainEq gt (back room f i (.binary .sub i (.unary .succ j)))
    (Procedure.chainEq gt (.unary gt (table f) h) (.small gt (next f j)))
  exact .chainEq gt e (.chainEq gt (.unary gt headP walkEq)
    (atValues room (.unary (table f) j) (.unary (course f) j) .zero).conjRight.conjLeft)

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
