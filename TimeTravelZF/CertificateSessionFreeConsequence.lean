import TimeTravelZF.CertificateSessionFreeLaw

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


def shield (p labels : Term m) (src : History.Row m) (x y : Term m) :=
  Formula.conj (trialReady D p labels src) (Session.Final.none D x y)

def shieldDeparture (A : Formula m) (x y z : Term m) :
    Procedure slot (trial D (.conj A (Session.Final.none D x y)) x y z)
      (D.numerical (rise x) (rise y) (rise z) (.var 0)).neg := by
  apply Session.Final.reject (D := D) (a := rise x) (table := rise y)
    (t := D.loop (rise x) (rise z) (.var 0))
  rw [← Session.Final.noneUp]
  exact .conjRight (A := A.weaken) (.logical (.premise (.succ .zero)))

/-- One exclusion, proved with just the certificate as local hypothesis,
covers both the initial loop and every restart at a maximal register. -/
def fromFree (room : Return.Room D.k slot) (size : Session.SessionRoom D.k slot)
    (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (p labels base aux y z : Term m) (src : History.Row m)
    (ready : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (trialReady D p labels src)))
    (step :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let H := slot.trialScope D ok v G (shield D p labels src x y) x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
        (H.tail 0) (slot.form (extend σ) (D.contract (m+1))))
    (answer :
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
        (cons (slot.form (extend σ) (freeResult D p labels base aux y src))
          (G.up.tail 0)) bottom)
    (start :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let H := slot.trialScope D ok v G (shield D p labels src x y) x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
        (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
          (H.up.tail 0))
        (slot.form (extend (extend σ))
          (Session.Final.idle D (rise (rise x)) (rise (rise y)) (.var 0)).neg)) :
    let x := Restart.payload p src labels (Travel.pair base aux)
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (D.active x y z).neg) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  let A := trialReady D p labels src
  let B := shield D p labels src x y
  let N := Session.Final.none D x y
  let C := freeResult D p labels base aux y src
  have allC := slot.universal (L := Inaccessible.Induction.language D.k) ok v u []
    (B := C.neg) answer.discharge
  have law := slot.replyLaw D room.toLoadRoom size.retention size.pairs p labels base aux y src
  have n := HistoryRow.apply (HistoryRow.apply (Row.history (law.run ok v G) _) ready) allC
  have both : Procedure slot [] (.imp A (.imp N B)) :=
    .impIntro (.impIntro (join room.wide (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))))
  have b := HistoryRow.apply (HistoryRow.apply (Row.history (both.run ok v G) _) ready) n
  have no := slot.underTrial D ok v G B x y z (slot.shieldDeparture D A x y z)
  have back := slot.reentryProof D size.reentry ok v G B x y z
  have terminal := slot.terminalLaw D room size.reentry ok v G B x y z start
  have r := slot.contractConsequence D room room.toRoom compat ok v u B x y z
    (D.occurrence (rise x) (rise y)) step no back terminal
  have rule : Procedure slot [] (.imp (.imp (D.active x y z) N.neg) (.imp N (D.active x y z).neg)) :=
    .impIntro (.impIntro (.impIntro (.impElim
      (.impElim (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero)))
      (.logical (.premise (.succ .zero))))))
  exact HistoryRow.apply (HistoryRow.apply (Row.history (rule.run ok v G) _) (HistoryRow.apply r b)) n

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot