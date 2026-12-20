import TimeTravelZF.CertificateSessionSplit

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


open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → prefixTest
open Inaccessible.Induction.Transfer.Funded (Model Packed.input Packed.fuel)
open Inaccessible.Induction.Countdown renaming lifted → upR
open TreeScan.Travel
set_option maxHeartbeats 4000000

open Dynamic
variable (D : Session)

theorem risePacked (x : Term m) :
    rise (Dynamic.packed D.fuel D.k x) = Dynamic.packed D.fuel D.k (rise x) := by
  unfold Dynamic.packed startInput
  rw [Restart.Cutoff.rootRise]
  simp only [rise,Term.rename_unary]

def sessionStop (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (room : Room D.k slot) (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (x : Term m) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (.ex (D.missed (rise x) (.var 0)))) := by
  let pol := D.policy
  let c := Term.unary (packedCost D.fuel) x
  let q := block D.k pol (Launch.amount c) (Dynamic.packed D.fuel D.k x)
  have stop := slot.transferTI ok compat v u q.raw (q.valid _ room.wide)
  let pass := unbounded (Δ := []) room pol c x
  have hit : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (Restart.Cutoff.failure D.k pol (Dynamic.packed D.fuel D.k x))) :=
    HistoryRow.apply stop (Row.history (pass.run ok v G) _)
  have eq := risePacked D x
  unfold Restart.Cutoff.failure at hit
  rw [eq] at hit
  exact hit


def registered (x : Term m) (R : Formula (m+1)) :=
  Formula.conj (Inputs.passes (prefixTest D.k D.policy) (fst (.var 0))
    (Dynamic.packed D.fuel D.k (rise x))) R

def sessionMaximum (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (room : Room D.k slot) (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (x : Term m) (R : Formula (m+1)) :
    let B := registered D x R
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (.imp (Register.above B .zero) (Register.maximum B))) := by
  let B := registered D x R
  have h := slot.registerMax ok v u room compat D.policy (.unary (packedCost D.fuel) x) x B
  have law : ArithmeticRow [] (Register.sound B (prefixTest D.k D.policy) (Dynamic.packed D.fuel D.k x)) := by
    unfold Register.sound
    rw [risePacked]
    exact .allIntro (.impIntro (.conjLeft (.logical (.premise .zero))))
  exact HistoryRow.apply h (Row.history ((Procedure.small room.wide law).run ok v G) _)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
