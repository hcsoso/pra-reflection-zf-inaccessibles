import TimeTravelZF.CertificateSessionContractSplit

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


def contractTrial (room : Return.Room D.k slot) (bounds : Room D.k slot)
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
        ((slot.trialScope D ok v G B x y z).up.tail 0)) bottom) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (.imp B (D.active x y z).neg)) := by
  have pop := slot.trialPopulated D ok v G B x y z
  have next := contractReturn (slot := slot) (D := D) room ok v.up
    (slot.trialScope D ok v G B x y z) (rise x) (rise y) (rise z) (.var 0) step
    (slot.underTrial D ok v G B x y z (.logical (.premise .zero)))
    (slot.underTrial D ok v G B x y z (.logical (.premise (.succ (.succ .zero))))) depart
  have reached := HistoryRow.apply back.discharge next
  have maximal := HistoryRow.apply
    (slot.sessionMaximum D ok v.up pop bounds compat (rise x) R) reached
  exact slot.trialEnd D ok v u bounds compat B x y z
    (slot.withWitness ok bounds.wide v.up pop maximal body)

structure ContractCases (S : Slot 2) (session : Session)
    (ok : S.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) where
  step :
    let x := Restart.payload p src labels (Travel.pair base aux)
    let H := S.trialScope session ok v G (trialReady session p labels src) x y z
    HistoryRow (Inaccessible.Induction.language session.k) Δ (.unary .succ w)
      (H.tail 0) (S.form (extend σ) (session.contract (m+1)))
  numerical :
    let x := Restart.payload p src labels (Travel.pair base aux)
    let H := S.trialScope session ok v G (trialReady session p labels src) x y z
    HistoryRow (Inaccessible.Induction.language session.k) Δ (.unary .succ w)
      (cons (S.form (extend σ) (resultAt session p labels base aux y z src)) (H.tail 0)) bottom
  maximal :
    let x := Restart.payload p src labels (Travel.pair base aux)
    let H := S.trialScope session ok v G (trialReady session p labels src) x y z
    HistoryRow (Inaccessible.Induction.language session.k) Δ (.unary .succ (.unary .succ w))
      (cons (S.form (extend (extend σ)) (Register.last (registered session (rise x) (session.occurrence (rise x) (rise y)))))
        (H.up.tail 0)) bottom

def ruleOutContract (room : Return.Room D.k slot) (size : Session.SessionRoom D.k slot)
    (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (p labels base aux y z : Term m) (src : History.Row m)
    (ready : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (trialReady D p labels src)))
    (proofs : ContractCases slot D ok v G p labels base aux y z src) :
    let x := Restart.payload p src labels (Travel.pair base aux)
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (D.active x y z).neg) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  have no := slot.rejectNumerical D room.toLoadRoom size.retention size.pairs ok v G
    p labels base aux y z src proofs.numerical
  have back := slot.reentryProof D size.reentry ok v G (trialReady D p labels src) x y z
  have r := slot.contractTrial D room room.toRoom compat ok v u
    (trialReady D p labels src) x y z (D.occurrence (rise x) (rise y))
    proofs.step no back proofs.maximal
  exact HistoryRow.apply r ready

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot