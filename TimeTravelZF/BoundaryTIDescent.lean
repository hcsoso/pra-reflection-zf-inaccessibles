import TimeTravelZF.BoundaryTICounterexample
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve.History
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c N p t h : Term n}

namespace Countdown
open HistoryInduction (Family member more progressive nonempty)
open Merge Generate.Command
set_option maxHeartbeats 550000

variable {m : Nat} {A : Formula (n+1)}
open PRA.Specialize


def closedStep (A : Formula (n+1)) := Formula.all (A.imp (atSuccessor A))

theorem openStep (A : Formula (n+1)) (t : Term n) :
    (atSuccessor A).instantiate t = A.instantiate (.unary .succ t) := by
  unfold atSuccessor Formula.instantiate
  rw [formulaComp]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp only [Fin.cases_zero,Term.subst_unary,Term.subst]
  | succ i => rfl

def drop (base : Proof Δ (A.instantiate .zero)) (next : Proof Δ (closedStep A))
    (fail : Proof Δ (bad k A b h)) :
    Proof Δ (bad k A b (request k h .zero)) := by
  let t := count k b h
  let u := count k b (request k h .zero)
  have old := Proof.conjRight fail
  have no := Proof.conjRight old
  have pos : Proof Δ (nonzeroTerm t) := .impIntro (.impElim (PRA.under _ no)
    (.replace A assumeEq.symmEq (PRA.under _ base)))
  have paid := step (.conjLeft old) pos
  have eq : Proof Δ (.eq t (.unary .succ u)) :=
    (Proof.impElim (zeroCases t) pos).eqTrans (mapOne .succ (Proof.conjRight (Proof.conjRight paid)).symmEq)
  have useStep : Proof Δ (.imp (A.instantiate u) (A.instantiate (.unary .succ u))) := by
    rw [← openStep]
    exact .allElim u next
  exact .conjIntro (.conjLeft paid) (.conjIntro (.conjLeft (.conjRight paid))
    (.impIntro (.impElim (PRA.under _ no) (.replace A (PRA.under _ eq.symmEq)
      (.impElim (PRA.under _ useStep) (.logical (.premise .zero)))))))

def initial (k : Nat) (no : Proof Δ (A.instantiate b).neg) :
    Proof Δ (nonempty (language k) (family k A b)) := by
  have start := seed (Δ := Δ) k b
  refine .exIntro (Permanent.tape k .zero) ?_
  rw [openMember]
  have state := Proof.conjRight start
  exact .conjIntro (.conjLeft start) (.conjIntro (.conjLeft state)
    (.impIntro (.impElim (PRA.under _ no)
      (.replace A (PRA.under _ (.conjRight state)) (.logical (.premise .zero))))))

end Countdown

end TimeTravelZF.Inaccessible.Induction
