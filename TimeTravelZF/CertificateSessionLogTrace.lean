import TimeTravelZF.CertificateSessionPullResult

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



variable {raw adm : Program 1}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)

def resultLog (p labels base aux z : Term m) (src : History.Row m) :=
  let x := Restart.payload p src labels (Travel.pair base aux)
  Travel.fst (papers (D.loop (rise x) (rise z) (.var 0)))

def logTrace (room : SeedRoom D.k slot)
    (site : D.site = Mode.Screen.site D.k raw adm)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) :
    let H := slot.resultScope D ok v G p labels base aux y z src
    let g := resultLog D p labels base aux z src
    Row Δ (.unary .succ w) (H.tail 0)
      (slot.form (extend σ) (Session.returnsTo (Mode.Screen.ordinary D.k raw) (rise base) g)) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  let t := D.loop (rise x) (rise z) (.var 0)
  let C := resultAt D p labels base aux y z src
  let H := slot.trialScope D ok v G (trialReady D p labels src) x y z
  have r := Session.pullResult (Δ := [C]) (D := D) room site
    (rise p) (rise base) (rise x) (rise y) t (rise src.tape) (.logical (.premise .zero))
  exact r.run ok v.up H

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot