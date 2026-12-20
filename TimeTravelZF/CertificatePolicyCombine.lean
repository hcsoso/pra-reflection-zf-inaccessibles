import TimeTravelZF.CertificatePolicyEntries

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

namespace Entries
open Inputs.Archive.Entries renaming valid → entryValid, step → entryStep, allAt → every
open Arithmetic.Certificate.Parameter.Gates (choose branchCheck tests)
variable {q r₀ t : Program 2} {x y i : Term n}

def combine (room : SeedRoom k slot) (point : Point slot q r₀ t (rise x) (rise y) (rise z))
    (a : Procedure slot Δ (every q g x)) (b : Procedure slot Δ (every r₀ g y)) :
    Procedure slot Δ (every t g z) := by
  let A := testBoth q r₀ t (rise g) (rise x) (rise y) (rise z) (.var 0)
  have h : Procedure slot Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,testBoth,Inputs.passes,Inputs.bad,Travel.pair,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.small room.wide (emptyPass _ _)))
    · simp only [A,testBoth,Inputs.passes,Inputs.bad,Travel.pair,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact next room point (rise g) (.var 0)
  have r := Procedure.allElim (size g) h
  simp only [A,testBoth,Inputs.passes,Inputs.bad,Travel.pair,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] at r
  exact .impElim (.impElim r a) b

end Entries

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
