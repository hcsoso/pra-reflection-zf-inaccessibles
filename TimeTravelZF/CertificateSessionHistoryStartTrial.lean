import TimeTravelZF.CertificateSessionHistoryStart

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Admissible Populated)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic
open Session.Final (lateIdle)
open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate
variable {m : Nat} {Δ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m}
variable (slot : Slot 2) (D : Session) {G : Ambient Δ w}
set_option maxHeartbeats 4000000

def lateIdleAtLast (room : Return.Room D.k slot) (re : Session.ReentryRoom D.k slot)
    (B : Formula m) (x y z : Term m) :
    let a := rise (rise x)
    let tab := rise (rise y)
    Procedure slot (lastContext D B x y z)
      (.imp (D.contract (m+2)) (.imp (Session.Final.none D a tab) (lateIdle D a tab (.var 0)))) := by
  refine .impElim (.impElim (Session.Final.lateIdleLaw (D := D) room re (rise (rise x))
    (rise (rise y)) (.var 0) (.var 1)) ?_) ?_
  · exact slot.readFinal D room.wide (rise x) (rise y) (.logical (.premise .zero))
  · rw [← weakenMiss]
    exact .logical (.premise (.succ (.succ (.succ .zero))))

def lateTerminalLaw (room : Return.Room D.k slot) (re : Session.ReentryRoom D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m)
    (start :
      let H := slot.trialScope D ok v G B x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
        (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
          (H.up.tail 0))
        (slot.form (extend (extend σ)) (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg)) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (slot.form (extend (extend σ)) (.imp (D.contract (m+2))
        (Session.Final.none D (rise (rise x)) (rise (rise y))).neg)) := by
  let T := D.contract (m+2)
  let N := Session.Final.none D (rise (rise x)) (rise (rise y))
  let I := lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)
  have h := slot.lateIdleAtLast D room re B x y z
  have law : Procedure slot (lastContext D B x y z) (.imp I.neg (.imp T N.neg)) := by
    refine .impElim (.impIntro (.impIntro (.impIntro (.impIntro ?_)))) h
    exact .impElim (.logical (.premise (.succ (.succ .zero))))
      (.impElim (.impElim (.logical (.premise (.succ (.succ (.succ .zero)))))
        (.logical (.premise (.succ .zero)))) (.logical (.premise .zero)))
  exact HistoryRow.apply (slot.underLast D ok v G B x y z law) start

/-- Apply the existing contract argument to an arbitrary later service,
    keeping the numerical answer and initial active state at their original scopes. -/
def fromLate (room : Return.Room D.k slot) (size : Session.SessionRoom D.k slot)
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
          (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg)) :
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
  have terminal := slot.lateTerminalLaw D room size.reentry ok v G B x y z start
  have r := slot.contractConsequence D room room.toRoom compat ok v u B x y z
    (D.occurrence (rise x) (rise y)) step no back terminal
  have rule : Procedure slot [] (.imp (.imp (D.active x y z) N.neg) (.imp N (D.active x y z).neg)) :=
    .impIntro (.impIntro (.impIntro (.impElim
      (.impElim (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero)))
      (.logical (.premise (.succ .zero))))))
  exact HistoryRow.apply (HistoryRow.apply (Row.history (rule.run ok v G) _) (HistoryRow.apply r b)) n

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
