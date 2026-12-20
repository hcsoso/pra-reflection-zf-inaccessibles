import TimeTravelZF.CertificatePolicyQuantifier

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

open Annotated (put params)
variable {A : Formula (n+1)}

namespace Register
open Countdown renaming lifted → upR
variable {R : Formula (n+1)}

def witness (R : Formula (n+1)) (b : Term n) :=
  Formula.conj R (Internal.lower (fst (.var 0)) (rise b))

def above (R : Formula (n+1)) (b : Term n) := Formula.ex (witness R b)

def last (R : Formula (n+1)) :=
  Formula.conj R (above (upR R) (.unary .succ (fst (.var 0)))).neg

def maximum (R : Formula (n+1)) := Formula.ex (last R)

def reach (R : Formula (n+1)) := above (upR R) (.var 0)

theorem upAbove (R : Formula (n+1)) (b : Term n) :
    (above R b).weaken = above (upR R) (rise b) := by
  have r : (rise b).rename (Fin.cases 0 (fun i => i.succ.succ)) = rise (rise b) := by
    unfold rise
    rw [← Term.subst_var ((b.rename _).rename _),Term.subst_rename,Term.subst_rename,
      ← Term.subst_var ((b.rename _).rename _),Term.subst_rename,Term.subst_rename]
    rfl
  simp only [above,witness,Formula.weaken,Formula.rename,upR,Internal.lower,
    Term.rename_binary,fst,Term.rename_unary,Term.rename,Fin.cases_zero,r]

theorem freeSlot (R : Formula (n+1)) (f : Fin (n+1) → Term m) :
    (upR R).subst (lift f) = R.subst (lift (f ∘ Fin.succ)) := by
  rw [upR,Formula.subst_rename]
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

theorem subAbove (R : Formula (n+1)) (b : Term n) (f : Fin n → Term m) :
    (above R b).subst f = above (R.subst (lift f)) (b.subst f) := by
  have e : (rise b).subst (lift f) = rise (b.subst f) := by
    unfold rise
    rw [Term.subst_rename,← Term.subst_var ((b.subst f).rename _),Term.subst_rename,termComp]
    congr 1
    funext i
    change (f i).rename Fin.succ = _
    rw [← Term.subst_rename,Term.subst_var]
  unfold above witness
  rw [Formula.subst,Formula.subst]
  change Formula.ex ((R.subst (lift f)).conj ((Internal.lower (fst (.var 0)) (rise b)).subst (lift f))) = _
  simp only [Formula.subst,Internal.lower,Term.subst_binary,fst,Term.subst_unary]
  rw [e]
  rfl

theorem upNo (R : Formula (n+1)) :
    (maximum R).neg.weaken = (maximum (upR R)).neg := by
  let f := Term.var ∘ (Fin.succ : Fin n → Fin (n+1))
  have eq : R.subst (lift f) = upR R := by
    unfold upR
    rw [← Formula.subst_var (R.rename _),Formula.subst_rename]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  have eq' : (upR R).subst (lift (lift f)) = upR (upR R) := by
    rw [freeSlot,← eq]
    unfold upR
    rw [← Formula.subst_var ((R.subst _).rename _),Formula.subst_rename,formulaComp]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  rw [Formula.weaken,← Formula.subst_var ((maximum R).neg.rename _),Formula.subst_rename]
  change (maximum R).neg.subst f = _
  unfold maximum
  simp only [Formula.neg,Formula.subst]
  change Formula.imp (.ex ((last R).subst (lift f))) .falsum = _
  unfold last
  simp only [Formula.neg,Formula.subst,subAbove,eq,eq',fst,Term.subst_unary]
  rfl

theorem reachAt (R : Formula (n+1)) (b : Term n) :
    (reach R).instantiate b = above R b := by
  rw [reach,Formula.instantiate,subAbove,freeSlot]
  have e : lift ((Fin.cases b Term.var) ∘ Fin.succ) = (Term.var : Fin (n+1) → Term (n+1)) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [e,Formula.subst_var]
  rfl

end Register

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
