import TimeTravelZF.CertificateSessionTrialCertificate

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


def rejectNumerical (room : LoadRoom D.k slot) (cap : TagRun.Fits D.k slot)
    (bound : formulaPeak (Session.pairLaw D.k Term.var) < slot.arity)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m)
    (exitCase : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      (cons (slot.form (extend σ) (resultAt D p labels base aux y z src))
        ((slot.trialScope D ok v G (trialReady D p labels src)
          (Restart.payload p src labels (Travel.pair base aux)) y z).tail 0)) bottom) :
    let B := trialReady D p labels src
    let x := Restart.payload p src labels (Travel.pair base aux)
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w) (H.tail 0)
      (slot.form (extend σ) (D.numerical (rise x) (rise y) (rise z) (.var 0)).neg) := by
  let B := trialReady D p labels src
  let x := Restart.payload p src labels (Travel.pair base aux)
  let H := slot.trialScope D ok v G B x y z
  let A := D.numerical (rise x) (rise y) (rise z) (.var 0)
  let C := resultAt D p labels base aux y z src
  have law : Procedure slot [] (.imp (.imp A C) (.imp C.neg A.neg)) :=
    .impIntro (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero)))
      (.impElim (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero))))))
  have eq := slot.trialCertificate D room cap bound ok v G p labels base aux y z src
  exact HistoryRow.apply (HistoryRow.apply (Row.history (law.run ok v.up H) _) eq) exitCase.discharge

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
