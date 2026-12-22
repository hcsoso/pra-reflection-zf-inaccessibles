import TimeTravelZF.CertificateSessionWitnessResult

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


def contractConsequence (room : Return.Room D.k slot) (bounds : Room D.k slot)
    (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (B : Formula m) (x y z : Term m) (R : Formula (m+1+1))
    (step : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      ((slot.trialScope D ok v G B x y z).tail 0)
      (slot.form (extend σ) (D.contract (m+1))))
    (depart : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      ((slot.trialScope D ok v G B x y z).tail 0)
      (slot.form (extend σ) (D.numerical (rise x) (rise y) (rise z) (.var 0)).neg))
    (back : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      (cons (slot.form (extend σ) (D.returning (rise x) (rise y) (rise z) (.var 0)))
        ((slot.trialScope D ok v G B x y z).tail 0))
      (slot.form (extend σ) (Register.above (registered D (rise x) R) .zero)))
    (body : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (registered D (rise x) R)))
        ((slot.trialScope D ok v G B x y z).up.tail 0))
      (slot.form (extend (extend σ)) (.imp (D.contract (m+2))
        (Session.Final.none D (rise (rise x)) (rise (rise y))).neg))) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (.imp B (.imp (D.active x y z) (Session.Final.none D x y).neg))) := by
  have pop := slot.trialPopulated D ok v G B x y z
  have next := contractReturn (slot := slot) (D := D) room ok v.up
    (slot.trialScope D ok v G B x y z) (rise x) (rise y) (rise z) (.var 0) step
    (slot.underTrial D ok v G B x y z (.logical (.premise .zero)))
    (slot.underTrial D ok v G B x y z (.logical (.premise (.succ (.succ .zero))))) depart
  have reached := HistoryRow.apply back.discharge next
  have maximal := HistoryRow.apply
    (slot.sessionMaximum D ok v.up pop bounds compat (rise x) R) reached
  let T := Formula.imp (D.contract (m+1)) (Session.Final.none D (rise x) (rise y)).neg
  have e : T.weaken = Formula.imp (D.contract (m+2))
      (Session.Final.none D (rise (rise x)) (rise (rise y))).neg := by
    rw [← Session.contractUp,← Session.Final.noneUp]
    rfl
  have done := slot.fromWitness ok bounds.wide v.up pop T maximal (by rw [e]; exact body)
  apply slot.trialConsequence D ok v u bounds compat B (Session.Final.none D x y).neg x y z
  rw [show (Session.Final.none D x y).neg.weaken =
    (Session.Final.none D (rise x) (rise y)).neg by rw [← Session.Final.noneUp]; rfl]
  exact HistoryRow.apply done step

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot