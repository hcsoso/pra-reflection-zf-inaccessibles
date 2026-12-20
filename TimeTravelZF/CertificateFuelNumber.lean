import TimeTravelZF.CertificateComposition

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Fuel
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

variable {g p q : Term n}

open Coding Stopping
def quote (t : Term 1) := program (TreeScan.Travel.Inputs.Test.term t)
def base := quote .zero
def step := Target.wrapP 3 (Target.wrapP 1 (Target.wrapP (program .succ)
  (Target.pair (.proj 1) (Target.c 0))))
def numbers := Target.iterate base step

theorem numbersEval (j : Nat) : numbers.eval (Fin.cases j Fin.elim0) = quote (.numeral j) := by
  induction j with
  | zero => exact Target.iterZero base step
  | succ j ih =>
    change (Target.iterate base step).eval _ = _
    rw [Target.iterSucc]
    unfold step
    rw [Target.wrapEq,Target.wrapEq,Target.wrapEq,Target.pairEq,
      project,last₂,Target.cEq]
    unfold numbers step at ih
    rw [ih]
    rfl

def next (i : Term n) : Proof Δ (.eq (.unary numbers (.unary .succ i))
    (unary (program .succ) (.unary numbers i))) := by
  let xs := slots i (.unary numbers i)
  have h : Proof Δ (.eq (.app (.proj 1) xs) (.unary numbers i)) := .equation (.proj 1 xs)
  exact (iterStep base step i).eqTrans
    (wrapAt 3 (wrapAt 1 (wrapAt (program .succ) (pairAt h (constantAt 0 xs)))))

def numbersOk (i : Term n) : Proof Δ (symbolOk .one (.unary numbers i)) := by
  let A := symbolOk .one (.unary numbers (.var (n := n+1) 0))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,symbolOk,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
        Term.subst_unary,Term.subst,Fin.cases_zero]
      exact (mapTwo Symbol.valid (iterBase base step) (.refl .one)).eqTrans
        (fixedSymbol (TreeScan.Travel.Inputs.Test.term (Term.zero (n := 1))))
    · simp only [A,symbolOk,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_one,
        Term.subst_unary,Term.subst,Fin.cases_zero]
      exact .impIntro ((mapTwo Symbol.valid (next _) (.refl .one)).eqTrans
        (oneOk .succ (.logical (.premise .zero))))
  simpa only [A,symbolOk,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
    Term.subst_unary,Term.subst,Fin.cases_zero] using Proof.allElim i h

end TimeTravelZF.Arithmetic.Certificate.Fuel