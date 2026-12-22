import TimeTravelZF.CertificateSessionFinalIdle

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


open Session.Final (idle)
open Inaccessible.Induction (language)

def idleAtLast (room : Return.Room D.k slot) (re : Session.ReentryRoom D.k slot)
    (B : Formula m) (x y z : Term m) :
    let a := rise (rise x)
    let tab := rise (rise y)
    Procedure slot (lastContext D B x y z)
      (.imp (D.contract (m+2)) (.imp (Session.Final.none D a tab) (idle D a tab (.var 0)))) := by
  refine .impElim (.impElim (Session.Final.idleLaw (D := D) room re (rise (rise x))
    (rise (rise y)) (.var 0) (.var 1)) ?_) ?_
  · exact slot.readFinal D room.wide (rise x) (rise y) (.logical (.premise .zero))
  · rw [← weakenMiss]
    exact .logical (.premise (.succ (.succ (.succ .zero))))

def terminalLaw (room : Return.Room D.k slot) (re : Session.ReentryRoom D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m)
    (start :
      let H := slot.trialScope D ok v G B x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
        (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
          (H.up.tail 0))
        (slot.form (extend (extend σ)) (idle D (rise (rise x)) (rise (rise y)) (.var 0)).neg)) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (slot.form (extend (extend σ)) (.imp (D.contract (m+2))
        (Session.Final.none D (rise (rise x)) (rise (rise y))).neg)) := by
  let T := D.contract (m+2)
  let N := Session.Final.none D (rise (rise x)) (rise (rise y))
  let I := idle D (rise (rise x)) (rise (rise y)) (.var 0)
  have h := slot.idleAtLast D room re B x y z
  have law : Procedure slot (lastContext D B x y z) (.imp I.neg (.imp T N.neg)) := by
    refine .impElim (.impIntro (.impIntro (.impIntro (.impIntro ?_)))) h
    exact .impElim (.logical (.premise (.succ (.succ .zero))))
      (.impElim (.impElim (.logical (.premise (.succ (.succ (.succ .zero)))))
        (.logical (.premise (.succ .zero)))) (.logical (.premise .zero)))
  exact HistoryRow.apply (slot.underLast D ok v G B x y z law) start

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot