import TimeTravelZF.CertificateSessionRestoreTrial

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 4000000
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (twin rebuilt)
open Template (HistoryRow Row)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Synthesis renaming request → requestWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register renaming pack → returnWord
open Dynamic


theorem tripFits : Session.TripRoom k (z.frame k P) := by
  have h := Nat.le_trans (frameTrip k) (z.frameSize k P)
  have a := Nat.max_le.mp h
  have b := Nat.max_le.mp a.2
  exact ⟨((z.bind k P).returns k (frameWidth k) (frameController k)).toLoadRoom, a.1, b.1, b.2⟩

def archiveTravel (rest fallback : Program 3) (cmd : Program 2) (a table t j : Term 29)
    (h : z.conclusionAt k P.guarded ((z.service k P.guarded rest fallback cmd).returning a table t j)) :
    z.conclusionAt k P.guarded ((z.service k P.guarded rest fallback cmd).restoredAt a table t j) := by
  let D := z.service k P.guarded rest fallback cmd
  let w := z.withJournal k P.guarded
  exact (z.frame k P.guarded).restoreFrom D (z.tripFits k P.guarded) (z.guardedFrame k P)
    (Template.Root.fields k width z.symbol) ((w.retained k).opened k) a table t j h

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
