import TimeTravelZF.CertificateLedgerTrialFinish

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
set_option maxHeartbeats 300000

open Dynamic
variable (D : Session)

open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate




/-- At the last occurrence the six local rules are already excluded. -/
structure PendingCases (S : Slot 2) (session : Session)
    (ok : S.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) where
  step :
    let x := Restart.payload p src labels (Travel.pair base aux)
    let H := S.trialScope session ok v G (trialReady session p labels src) x y z
    HistoryRow (Inaccessible.Induction.language session.k) Δ (.unary .succ w)
      (H.tail 0) (S.form (extend σ) (session.contract (m+1)))
  terminal :
    let x := Restart.payload p src labels (Travel.pair base aux)
    let B := trialReady session p labels src
    let H := S.trialScope session ok v G B x y z
    let Γ := cons (S.form (extend (extend σ)) (Register.last (occurrences session (rise x) (rise y))))
      (H.up.tail 0)
    let row := HistoryRow (Inaccessible.Induction.language session.k) Δ (.unary .succ (.unary .succ w)) Γ
    row (S.form (extend (extend σ)) (.conj (session.unavailable (.var 0))
      (.conj (session.missed (rise (rise x)) (.var 1)) B.weaken.weaken))) → row bottom

def useNumerical (room : Session.SessionRoom D.k slot)
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m)
    (numerical :
      let H := slot.resultScope D ok v G p labels base aux y z src
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w) (H.tail 0) bottom)
    (remaining : PendingCases slot D ok v G p labels base aux y z src) :
    ContractCases slot D ok v G p labels base aux y z src :=
  let x := Restart.payload p src labels (Travel.pair base aux)
  ⟨remaining.step,numerical,remaining.terminal
    (slot.disabledTrial D room gate ok v G (trialReady D p labels src) x y z)⟩

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot