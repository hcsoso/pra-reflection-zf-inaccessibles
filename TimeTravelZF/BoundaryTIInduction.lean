import TimeTravelZF.BoundaryTIDescent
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


theorem liftedBase (A : Formula (n+1)) :
    (A.instantiate .zero).weaken = (lifted A).instantiate .zero := by
  unfold Formula.weaken Formula.instantiate lifted
  rw [← Formula.subst_var ((A.subst _).rename _),Formula.subst_rename,formulaComp,Formula.subst_rename]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => exact Term.subst_zero _
  | succ i => rfl

theorem liftedStep (A : Formula (n+1)) :
    (closedStep A).weaken = closedStep (lifted A) := by
  let σ : Fin n → Term (n+1) := fun i => .var i.succ
  have e (P : Formula (n+1)) : lifted P = P.subst (lift σ) := by
    unfold lifted
    rw [← Formula.subst_var (P.rename _),Formula.subst_rename]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  change Formula.all ((lifted A).imp (lifted (atSuccessor A))) = _
  rw [e,e,Specialize.successor]
  rfl

def progress (k : Nat) (A : Formula (n+1)) (b : Term n) :
    Proof ((A.instantiate b).neg :: closedStep A :: A.instantiate .zero :: Δ)
      (progressive (language k) (family k A b)) := by
  let t : Term (n+1) := request k (.var 0) .zero
  let M := member (language k) (family k A b)
  let Γ := M :: [(A.instantiate b).neg.weaken,(closedStep A).weaken,
    (A.instantiate .zero).weaken] ++ Δ.map Formula.weaken
  have old : Proof Γ (bad k (lifted A) (rise b) (.var 0)) := .logical (.premise .zero)
  have base : Proof Γ (A.instantiate .zero).weaken :=
    .logical (.premise (.succ (.succ (.succ .zero))))
  have next : Proof Γ (closedStep A).weaken := .logical (.premise (.succ (.succ .zero)))
  rw [liftedBase] at base
  rw [liftedStep] at next
  have after := drop base next old
  refine .allIntro (.impIntro (.exIntro t ?_))
  refine .conjIntro ?_ ?_
  · simp only [Formula.subst,Term.subst_binary,Term.subst_one,Term.subst,Fin.cases_zero]
    exact properSnoc (.var 0) _
  · change Proof _ (((member (language k) (family k A b)).rename
      (Fin.cases 0 (fun i => i.succ.succ))).instantiate t)
    rw [openNext]
    exact after

/-- Arithmetic induction is obtained inside U from one instance of
maximality. The induction formula need not be quantifier-free. -/
def atBound (k : Nat) (A : Formula (n+1)) (b : Term n) :
    HistoryInduction.Proof (language k) Δ
      (.imp (A.instantiate .zero) (.imp (closedStep A) (A.instantiate b))) := by
  refine .impIntro (.impIntro (.mp (.arithmetic (.peirce (B := .falsum))) (.impIntro ?_)))
  have bad := HistoryInduction.refute (language k) (family k A b)
    (.arithmetic (initial k (.logical (.premise .zero)))) (.arithmetic (progress (Δ := Δ) k A b))
  exact .mp (.arithmetic (.impIntro (.absurd (.logical (.premise .zero))))) bad

def induction (k : Nat) (A : Formula (n+1)) :
    HistoryInduction.Proof (language k) Δ
      (.imp (A.instantiate .zero) (.imp (closedStep A) (.all A))) := by
  refine .impIntro (.impIntro (.allIntro ?_))
  have h := atBound (Δ := (closedStep A).weaken :: (A.instantiate .zero).weaken :: Δ.map Formula.weaken)
    k (lifted A) (.var 0)
  rw [← liftedBase, ← liftedStep] at h
  unfold lifted at h
  rw [Formula.open_fresh] at h
  exact .mp (.mp h (.arithmetic (.logical (.premise (.succ .zero)))))
    (.arithmetic (.logical (.premise .zero)))

end Countdown

end TimeTravelZF.Inaccessible.Induction
