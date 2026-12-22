import TimeTravelZF.CertificateSessionIdleTrial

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

def allReplies (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (x y : Term m)
    (answer : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      (cons (slot.form (extend σ) (Session.Final.reply D (rise x) (rise y) (.var 0)))
        (G.up.tail 0)) bottom) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (Session.Final.none D x y)) :=
  slot.universal (L := Inaccessible.Induction.language D.k) ok v u []
    (B := (Session.Final.reply D (rise x) (rise y) (.var 0)).neg) answer.discharge

/-- The numerical reply to the first request and those to any subsequent
requests use different contexts. The second premise binds the answering
state itself. No equality with the initial service loop is required. -/
def fromIdle (room : Return.Room D.k slot) (size : Session.SessionRoom D.k slot)
    (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (p labels base aux y z : Term m) (src : History.Row m)
    (ready : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (trialReady D p labels src)))
    (step :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let H := slot.trialScope D ok v G (trialReady D p labels src) x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
        (H.tail 0) (slot.form (extend σ) (D.contract (m+1))))
    (first :
      let H := slot.resultScope D ok v G p labels base aux y z src
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w) (H.tail 0) bottom)
    (answer :
      let x := Restart.payload p src labels (Travel.pair base aux)
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
        (cons (slot.form (extend σ) (Session.Final.reply D (rise x) (rise y) (.var 0)))
          (G.up.tail 0)) bottom)
    (start :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let H := slot.trialScope D ok v G (trialReady D p labels src) x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
        (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
          (H.up.tail 0))
        (slot.form (extend (extend σ))
          (Session.Final.idle D (rise (rise x)) (rise (rise y)) (.var 0)).neg)) :
    let x := Restart.payload p src labels (Travel.pair base aux)
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (D.active x y z).neg) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  let B := trialReady D p labels src
  let N := Session.Final.none D x y
  have no := slot.rejectNumerical D room.toLoadRoom size.retention size.pairs ok v G
    p labels base aux y z src first
  have back := slot.reentryProof D size.reentry ok v G B x y z
  have terminal := slot.terminalLaw D room size.reentry ok v G B x y z start
  have r := slot.contractConsequence D room room.toRoom compat ok v u B x y z
    (D.occurrence (rise x) (rise y)) step no back terminal
  have rule : Procedure slot [] (.imp (.imp (D.active x y z) N.neg) (.imp N (D.active x y z).neg)) :=
    .impIntro (.impIntro (.impIntro (.impElim
      (.impElim (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero)))
      (.logical (.premise (.succ .zero))))))
  exact HistoryRow.apply (HistoryRow.apply (Row.history (rule.run ok v G) _) (HistoryRow.apply r ready))
    (slot.allReplies D ok v u x y answer)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot