import TimeTravelZF.CertificatePolicyContinue

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Stable Admissible Populated)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}
variable (slot : Slot 2)

open Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
variable {G : Ambient Δ w}


open Restart.Cutoff.Guarded



open Restart.Cutoff.Guarded.Register
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks

def registerMax (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G) {k : Nat}
    (room : Room k slot) (compat : slot.Compatible (Inaccessible.Induction.language k))
    (pol : Program 3) (c a : Term m) (R : Formula (m+1)) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (slot.form σ (.imp (sound R (checks k pol) (Launch.root k c a))
        (.imp (above R .zero) (Register.maximum R)))) := by
  have r := slot.bounded ok v u room compat pol c a (reach R)
  rw [reachAt] at r
  have t := (continueRun (Δ := []) room.wide k pol c a R).run ok v G
  let cut := conclude (sound R (checks k pol) (Launch.root k c a)) (above R .zero)
    (Register.maximum R) (keep k pol c a (reach R))
  have q := (Procedure.small room.wide cut).run ok v G
  exact HistoryRow.apply (HistoryRow.apply (Row.history q _) r) (Row.history t _)

def fiveMax (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G) {k : Nat}
    (room : Room k slot) (compat : slot.Compatible (Inaccessible.Induction.language k))
    (pol : Program 3) (c a : Term m) (A B C D E : Formula (m+1)) :
    let R := five (checks k pol) (Launch.root k c a) A B C D E
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (slot.form σ (.imp (above R .zero) (Register.maximum R))) := by
  let q := checks k pol
  let g := Launch.root k c a
  let h := fiveSound (Δ := []) q g A B C D E
  have d := (Procedure.small room.wide h).run ok v G
  exact HistoryRow.apply (slot.registerMax ok v u room compat pol c a (five q g A B C D E))
    (Row.history d _)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
