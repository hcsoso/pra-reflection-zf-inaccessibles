import TimeTravelZF.CertificatePolicyFailure

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Gates
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {x y z : Term n} {σ : Fin m → Term n}
variable {u v p : Program m}
open ArithmeticRow
variable {w : Term n} {slot : Slot 2}
variable {A B : Formula n}

open Inputs
variable {q : Program 2} {i : Term n}


def reverse (a i : Term n) :
    ArithmeticRow Δ (.eq (plus a i) (.binary (walk .succ) i a)) := by
  let f : Fin 2 → Term n := Fin.cases a (Fin.cases i Fin.elim0)
  exact .binaryApp (walk .succ) (.project f 1) (.project f 0)

def zeroStep (a : Term n) : ArithmeticRow Δ (.eq (plus a .zero) a) := by
  let f : Fin 1 → Term n := Fin.cases a Fin.elim0
  exact (reverse a .zero).eqTrans (ArithmeticRow.eqTrans
    ⟨recBase a (.proj 0) (succ.apply₁ (.proj 1)),fun _ _ => trivial⟩ (.project f 0))

def succStep (a i : Term n) :
    ArithmeticRow Δ (.eq (plus a (.unary .succ i)) (.unary .succ (plus a i))) := by
  let f : Fin 3 → Term n :=
    Fin.cases i (Fin.cases (.binary (walk .succ) i a) (Fin.cases a Fin.elim0))
  have h : ArithmeticRow Δ (.eq (.binary (walk .succ) (.unary .succ i) a)
      (.app (succ.apply₁ (.proj 1)) f)) :=
    ⟨recStep i a (.proj 0) (succ.apply₁ (.proj 1)),fun _ _ => trivial⟩
  exact (reverse a _).eqTrans (h.eqTrans (.unaryApp .succ
    ((ArithmeticRow.project f 1).eqTrans (reverse a i).symmEq)))

def truncate (gt : 3 < slot.arity) (q : Program 2) (i x d : Term n) :
    Procedure slot Δ (shorter q i x d) := by
  let A := shorter q (rise i) (rise x) (.var 0)
  have h : Procedure slot Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,shorter,passes,bad,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact .small gt (.impIntro ((ArithmeticRow.binary (check q) (zeroStep i).symmEq
        (.refl x)).eqTrans (.logical (.premise .zero))))
    · simp only [A,shorter,passes,bad,plus,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero)))
        (.conjLeft (tests (q := q) (i := plus (rise i) (.var 0)) (x := rise x) gt
          (.small gt ((ArithmeticRow.binary (check q) (succStep _ _).symmEq (.refl _)).eqTrans
            (.logical (.premise .zero))))))))
  simpa only [A,shorter,passes,bad,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Procedure.allElim d h

def below (gt : 3 < slot.arity) (h : ArithmeticRow Δ (passes q i x))
    (e : ArithmeticRow Δ (Internal.lower i y)) : Procedure slot Δ (passes q y x) :=
  .impElim (truncate gt q y x (.binary .sub i y))
    (.small gt ((ArithmeticRow.binary (check q) e (.refl x)).eqTrans h))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Gates
