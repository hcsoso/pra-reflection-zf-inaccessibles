import TimeTravelZF.CertificateSessionReentryProof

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


structure Remaining (S : Slot 2) (session : Session)
    (ok : S.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) where
  step : Session.Step S session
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

def supplyReentry (room : Session.ReentryRoom D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m)
    (r : Remaining slot D ok v G p labels base aux y z src) :
    Alternatives slot D ok v G p labels base aux y z src := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  exact ⟨D.occurrence (rise x) (rise y), r.step, r.numerical,
    slot.reentryProof D room ok v G (trialReady D p labels src) x y z, r.maximal⟩

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
