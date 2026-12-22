import TimeTravelZF.CertificateSessionReplyCertificate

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


def freeResult (p labels base aux y : Term m) (src : History.Row m) :=
  let x := Restart.payload p src labels (Travel.pair base aux)
  D.certified (rise p) (rise base) (rise x) (rise y) (.var 0) (rise src.tape)

/-- An answer to any request carries a certificate at its own state. -/
def replyLaw (room : LoadRoom D.k slot) (cap : TagRun.Fits D.k slot)
    (bound : formulaPeak (Session.pairLaw D.k Term.var) < slot.arity)
    (p labels base aux y : Term m) (src : History.Row m) :
    let x := Restart.payload p src labels (Travel.pair base aux)
    let C := freeResult D p labels base aux y src
    Procedure slot [] (.imp (trialReady D p labels src)
      (.imp (.all C.neg) (Session.Final.none D x y))) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  let C := freeResult D p labels base aux y src
  let R := Session.Final.reply D (rise x) (rise y) (.var 0)
  let B := trialReady D p labels src
  let Γ := [R,(Formula.all C.neg).weaken,B.weaken]
  refine .impIntro (.impIntro (.allIntro (.impIntro ?_)))
  have d : Procedure slot Γ (Formula.all C.neg).weaken := .logical (.premise (.succ .zero))
  have e := Procedure.allElim (.var 0) d
  change Procedure _ _ ((C.neg.rename (Fin.cases 0 (fun i => i.succ.succ))).instantiate (.var 0)) at e
  rw [Formula.open_fresh] at e
  have r : Procedure slot Γ R := .logical (.premise .zero)
  simp only [R,x,liftInput] at r
  refine e.impElim ?_
  simp only [C,freeResult,liftInput]
  refine (Session.certifyReply (D := D) (base := rise base) (aux := rise aux)
    (p := rise p) (src := liftRow src) (labels := rise labels) (table := rise y)
    (t := .var 0) room cap bound ?_ r)
  · rw [← Session.liftStart]
    exact .logical (.premise (.succ (.succ .zero)))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot