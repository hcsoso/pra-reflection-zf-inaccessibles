import TimeTravelZF.BoundaryTIProper
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve.History
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c N p t h : Term n}

namespace Schedule
open HistoryInduction (Family member more progressive nonempty)
set_option maxHeartbeats 600000

/-- Two parameters, first the predecessor of the budget, then the
schedule parameter. The existential records the length of a prefix. -/
def family (f : Program 3) : Family 2 where
  budgetPred := .var 0
  property := .ex (.eq (.var 1) (tapeOf f (.var 2) (.var 3) (.var 0)))

def failure (k : Nat) (f : Program 3) : Formula 2 :=
  .ex ((game k).accepts f (.var 1) (.var 2) (.var 0)).neg

def accepted (k : Nat) (f : Program 3) (b p i : Term n) :=
  Formula.eq (.binary (Machine.legality k) (.unary .succ b) (tapeOf f b p i)) .one

def occurrence (f : Program 3) (b p i : Term n) :
    Proof Δ (.ex (.eq (rise (tapeOf f b p i)) (tapeOf f (rise b) (rise p) (.var 0)))) := by
  refine .exIntro i ?_
  simp only [Formula.instantiate,Formula.subst,tapeOf,historyTerm,Term.subst_ternary,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
  exact .refl _

def allowed (k : Nat) (f : Program 3) (b p i : Term n)
    (no : Proof Δ (Formula.ex (accepted k f (rise b) (rise p) (.var 0)).neg).neg) :
    Proof Δ (accepted k f b p i) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd
    (.impElim (PRA.under _ no) (.exIntro i ?_))))
  simp only [Formula.instantiate,Formula.neg,Formula.subst,accepted,tapeOf,historyTerm,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
  exact .logical (.premise .zero)

def initial (k : Nat) (f : Program 3) :
    Proof [(failure k f).neg] (nonempty (language k) (family f)) := by
  let t := tapeOf f (n := 2) (.var 0) (.var 1) .zero
  have ok := allowed (Δ := [(failure k f).neg]) k f (.var 0) (.var 1) .zero (.logical (.premise .zero))
  refine .exIntro t ?_
  simp only [member,language,family,Formula.instantiate,Formula.subst,tapeOf,historyTerm,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_one,Term.rename,
    Term.subst,Fin.cases_zero]
  exact .conjIntro ok (occurrence f (.var 0) (.var 1) .zero)

end Schedule

end TimeTravelZF.Inaccessible.Induction
