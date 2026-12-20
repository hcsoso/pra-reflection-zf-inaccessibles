import TimeTravelZF.CertificateSessionReject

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


/-- The branch proofs are checked in the same context as the failed index.
Only the maximal occurrence introduces one more number variable. -/
structure Alternatives (S : Slot 2) (session : Session)
    (ok : S.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) where
  occurrence : Formula (m+1+1)
  step : Session.Step S session
  numerical :
    let x := Restart.payload p src labels (Travel.pair base aux)
    let H := S.trialScope session ok v G (trialReady session p labels src) x y z
    HistoryRow (Inaccessible.Induction.language session.k) Δ (.unary .succ w)
      (cons (S.form (extend σ) (resultAt session p labels base aux y z src)) (H.tail 0)) bottom
  reentry :
    let x := Restart.payload p src labels (Travel.pair base aux)
    let H := S.trialScope session ok v G (trialReady session p labels src) x y z
    HistoryRow (Inaccessible.Induction.language session.k) Δ (.unary .succ w)
      (cons (S.form (extend σ) (session.returning (rise x) (rise y) (rise z) (.var 0))) (H.tail 0))
      (S.form (extend σ) (Register.above (registered session (rise x) occurrence) .zero))
  maximal :
    let x := Restart.payload p src labels (Travel.pair base aux)
    let H := S.trialScope session ok v G (trialReady session p labels src) x y z
    HistoryRow (Inaccessible.Induction.language session.k) Δ (.unary .succ (.unary .succ w))
      (cons (S.form (extend (extend σ)) (Register.last (registered session (rise x) occurrence)))
        (H.up.tail 0)) bottom

def ruleOut (room : Return.Room D.k slot) (cap : TagRun.Fits D.k slot)
    (bound : formulaPeak (Session.pairLaw D.k Term.var) < slot.arity)
    (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (p labels base aux y z : Term m) (src : History.Row m)
    (ready : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (trialReady D p labels src)))
    (proofs : Alternatives slot D ok v G p labels base aux y z src) :
    let x := Restart.payload p src labels (Travel.pair base aux)
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (D.active x y z).neg) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  have no := slot.rejectNumerical D room.toLoadRoom cap bound ok v G p labels base aux y z src
    proofs.numerical
  have r := slot.closeTrial D room room.toRoom compat proofs.step ok v u
    (trialReady D p labels src) x y z proofs.occurrence no proofs.reentry proofs.maximal
  exact HistoryRow.apply r ready

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
