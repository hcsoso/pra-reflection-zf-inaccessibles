import TimeTravelZF.CertificateSessionFinalStart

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




open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)

def lateResult (p labels base aux y : Term m) (src : History.Row m) (t : Term (m+2)) :=
  let x := Restart.payload p src labels (Travel.pair base aux)
  let a := rise (rise x)
  let tab := rise (rise y)
  Formula.imp (D.contract (m+2)) (.imp (.eq (clock t) (fst (.var 0)))
    (.imp (D.active a tab t)
      (D.certified (rise (rise p)) (rise (rise base)) a tab (D.loop a t (.var 1))
        (rise (rise src.tape)))))

def lateProof (room : Return.Room D.k slot) (size : Session.SessionRoom D.k slot)
    (p labels base aux y z : Term m) (src : History.Row m) (t : Term (m+2)) :
    let B := trialReady D p labels src
    let x := Restart.payload p src labels (Travel.pair base aux)
    Procedure slot (lastContext D B x y z) (lateResult D p labels base aux y src t) := by
  let B := trialReady D p labels src
  let x := Restart.payload p src labels (Travel.pair base aux)
  let Γ := lastContext D B x y z
  have ready : Procedure slot Γ B.weaken.weaken := .logical (.premise (.succ (.succ .zero)))
  unfold B trialReady at ready
  rw [Session.liftStart,Session.liftStart] at ready
  have last := slot.readFinal D room.wide (rise x) (rise y) (Ξ := Γ) (.logical (.premise .zero))
  have miss : Procedure slot Γ (D.missed (rise (rise x)) (.var 1)) := by
    rw [← weakenMiss]
    exact .logical (.premise (.succ (.succ (.succ .zero))))
  have step := Session.Final.certifyStart (D := D) room size (rise (rise p)) (rise (rise labels))
    (rise (rise base)) (rise (rise aux)) (rise (rise y)) (.var 0) t (.var 1)
    (liftRow (liftRow src)) ready
  have turn : Procedure slot Γ (.imp (D.contract (m+2))
      (.imp (finalRegister D (rise (rise x)) (rise (rise y)) (.var 0))
        (.imp (D.missed (rise (rise x)) (.var 1)) (.imp (.eq (clock t) (fst (.var 0)))
          (.imp (D.active (rise (rise x)) (rise (rise y)) t)
            (D.certified (rise (rise p)) (rise (rise base)) (rise (rise x)) (rise (rise y))
              (D.loop (rise (rise x)) t (.var 1)) (rise (rise src.tape)))))))) := by
    simp only [x,liftInput]
    exact step
  refine .impElim (.impElim (.impElim (.impIntro (.impIntro (.impIntro (.impIntro ?_)))) turn) last) miss
  exact .impElim (.impElim (.impElim (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise .zero))) (.logical (.premise (.succ (.succ .zero)))))
    (.logical (.premise (.succ .zero)))

def lateTrial (room : Return.Room D.k slot) (size : Session.SessionRoom D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) (t : Term (m+2)) :
    let B := trialReady D p labels src
    let x := Restart.payload p src labels (Travel.pair base aux)
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (slot.form (extend (extend σ)) (lateResult D p labels base aux y src t)) :=
  slot.underLast D ok v G _ _ y z (slot.lateProof D room size p labels base aux y z src t)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot