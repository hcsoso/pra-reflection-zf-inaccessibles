import TimeTravelZF.CertificateSessionTrial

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

open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate


def trialReturn (room : Return.Room D.k slot) (step : Session.Step slot D)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w) (H.tail 0)
      (slot.form (extend σ) (.imp (D.numerical (rise x) (rise y) (rise z) (.var 0)).neg
        (D.returning (rise x) (rise y) (rise z) (.var 0)))) := by
  refine slot.underTrial D ok v G B x y z (.impIntro ?_)
  exact Session.respond (D := D) (a := rise x) (table := rise y) (t := rise z)
    (j := .var 0) room step (.logical (.premise (.succ .zero)))
    (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise .zero))

def closeTrial (room : Return.Room D.k slot) (bounds : Room D.k slot)
    (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (step : Session.Step slot D)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (B : Formula m) (x y z : Term m) (R : Formula (m+1+1))
    (depart : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      ((slot.trialScope D ok v G B x y z).tail 0)
      (slot.form (extend σ) (D.numerical (rise x) (rise y) (rise z) (.var 0)).neg))
    (back : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      (cons (slot.form (extend σ) (D.returning (rise x) (rise y) (rise z) (.var 0)))
        ((slot.trialScope D ok v G B x y z).tail 0))
      (slot.form (extend σ) (Register.above (registered D (rise x) R) .zero)))
    (body : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (registered D (rise x) R)))
        ((slot.trialScope D ok v G B x y z).up.tail 0)) bottom) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (.imp B (D.active x y z).neg)) := by
  have pop := slot.trialPopulated D ok v G B x y z
  have next := HistoryRow.apply (slot.trialReturn D room step ok v G B x y z) depart
  have reached := HistoryRow.apply back.discharge next
  have maximal := HistoryRow.apply
    (slot.sessionMaximum D ok v.up pop bounds compat (rise x) R) reached
  exact slot.trialEnd D ok v u bounds compat B x y z
    (slot.withWitness ok bounds.wide v.up pop maximal body)

theorem liftInput (p labels base aux : Term m) (src : History.Row m) :
    rise (Restart.payload p src labels (Travel.pair base aux)) =
      Restart.payload (rise p) (liftRow src) (rise labels) (Travel.pair (rise base) (rise aux)) := by
  simp only [Restart.payload,Travel.pair,History.Generate.encode,liftRow,rise,Term.rename_binary]
  all_goals rfl

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
