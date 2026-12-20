import TimeTravelZF.CertificatePolicyProgress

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

def sound (R : Formula (n+1)) (q : Program 2) (g : Term n) :=
  Formula.all (.imp R (Inputs.passes q (fst (.var 0)) (rise g)))

theorem upSound (R : Formula (n+1)) (q : Program 2) (g : Term n) :
    (sound R q g).weaken = sound (upR R) q (rise g) := by
  have r : (rise g).rename (Fin.cases 0 (fun i => i.succ.succ)) = rise (rise g) := by
    unfold rise
    rw [← Term.subst_var ((g.rename _).rename _),Term.subst_rename,Term.subst_rename,
      ← Term.subst_var ((g.rename _).rename _),Term.subst_rename,Term.subst_rename]
    rfl
  simp only [sound,Inputs.passes,Inputs.bad,Formula.weaken,Formula.rename,upR,
    Term.rename_binary,fst,Term.rename_unary,Term.rename,Term.rename_zero,Fin.cases_zero,r]

def passesAt {q : Program 2} (gt : 3 < slot.arity)
    (valid : ArithmeticRow Δ (sound R q g)) (h : Procedure slot Δ (above R b)) :
    Procedure slot Δ (Inputs.passes q b g) := by
  have rule : Procedure slot Δ (.imp (sound R q g) (.imp (above R b) (Inputs.passes q b g))) := by
    let Γ := above R b :: sound R q g :: Δ
    let Ξ := witness R b :: Γ.map Formula.weaken
    have first : ArithmeticRow Ξ (witness R b) := .logical (.premise .zero)
    have all : ArithmeticRow Ξ (sound R q g).weaken := .logical (.premise (.succ (.succ .zero)))
    have d := ArithmeticRow.allElim (.var 0) all
    change ArithmeticRow Ξ (((Formula.imp R (Inputs.passes q (fst (.var 0)) (rise g))).rename
      (Fin.cases 0 (fun i => i.succ.succ))).instantiate (.var 0)) at d
    rw [Formula.open_fresh] at d
    refine .impIntro (.impIntro (.eliminate (.logical (.premise .zero)) ?_))
    simp only [Inputs.passes,Inputs.bad,Formula.weaken,Formula.rename,Term.rename_binary,Term.rename_zero]
    exact Arithmetic.Certificate.Parameter.Gates.below gt (d.impElim first.conjLeft) first.conjRight
  exact .impElim (.impElim rule (.small gt valid)) h

end Register

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
