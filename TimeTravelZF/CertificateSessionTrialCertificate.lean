import TimeTravelZF.CertificateSessionTrialReturn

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


def trialReady (p labels : Term m) (src : History.Row m) :=
  Restart.available D.k (History.header (startInput D.fuel D.k p)) src labels

def resultAt (p labels base aux y z : Term m) (src : History.Row m) :=
  let x := Restart.payload p src labels (Travel.pair base aux)
  D.certified (rise p) (rise base) (rise x) (rise y)
    (D.loop (rise x) (rise z) (.var 0)) (rise src.tape)

def trialCertificate (room : LoadRoom D.k slot) (cap : TagRun.Fits D.k slot)
    (bound : formulaPeak (Session.pairLaw D.k Term.var) < slot.arity)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) :
    let B := trialReady D p labels src
    let x := Restart.payload p src labels (Travel.pair base aux)
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w) (H.tail 0)
      (slot.form (extend σ) (.imp (D.numerical (rise x) (rise y) (rise z) (.var 0))
        (resultAt D p labels base aux y z src))) := by
  let B := trialReady D p labels src
  let x := Restart.payload p src labels (Travel.pair base aux)
  apply slot.underTrial D ok v G B x y z
  simp only [resultAt,x,liftInput]
  refine .impIntro (Session.certify (D := D) (base := rise base) (aux := rise aux)
    (p := rise p) (src := liftRow src) (labels := rise labels) (table := rise y)
    (t := rise z) (j := .var 0) room cap bound ?_ (.logical (.premise .zero)))
  rw [← Session.liftStart]
  exact .logical (.premise (.succ (.succ .zero)))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
