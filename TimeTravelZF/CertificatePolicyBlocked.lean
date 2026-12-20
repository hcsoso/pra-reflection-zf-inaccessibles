import TimeTravelZF.CertificatePolicySafety

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

def unbounded (room : Room k slot) (pol : Program 3) (c a : Term n) :
    Procedure slot Δ (.imp (failure k pol (Launch.root k c a)).neg
      (infinite k pol (Launch.amount c) (Launch.root k c a))) := by
  refine .impIntro (.allIntro ?_)
  let A := (failure k pol (Launch.root k c a)).neg
  have no : ArithmeticRow (A.weaken :: Δ.map Formula.weaken) A.weaken := .logical (.premise .zero)
  have lift : A.weaken = (failure k pol (rise (Launch.root k c a))).neg := by
    simp only [A,failure,Inputs.passes,Inputs.bad,Formula.neg,Formula.weaken,Formula.rename,Term.rename_binary,
      Term.rename_zero,Term.rename,Fin.cases_zero]
    have r (z : Term n) :
        (rise z).rename (Fin.cases 0 (fun i => i.succ.succ)) = rise (rise z) := by
      unfold rise
      rw [← Term.subst_var ((z.rename _).rename _),Term.subst_rename,Term.subst_rename,
        ← Term.subst_var ((z.rename _).rename _),Term.subst_rename,Term.subst_rename]
      rfl
    rw [r]
  have stop : ArithmeticRow (A.weaken :: Δ.map Formula.weaken) (failure k pol (rise (Launch.root k c a))).neg := lift ▸ no
  rw [rootRise] at stop
  rw [rootRise]
  simp only [Launch.amount,rise,Term.rename_unary]
  exact securePath room (.small room.wide (Guarded.allowed stop (.unary .succ (.var 0))))

def block (k : Nat) (pol : Program 3) (b g : Term n) :
    InductionRow (language k) [] (.imp (.imp (failure k pol g).neg (infinite k pol b g))
      (failure k pol g)) := by
  refine .impIntro (.mp (.arithmetic (.peirce (B := .falsum))) (.impIntro ?_))
  exact .mp (.arithmetic (.impIntro (.absurd (.logical (.premise .zero)))))
    (.mp (impossible k pol b g) (.mp (.arithmetic (.logical (.premise (.succ .zero))))
      (.arithmetic (.logical (.premise .zero)))))

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
