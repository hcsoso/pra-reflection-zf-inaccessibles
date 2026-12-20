import TimeTravelZF.CertificateSessionCertificates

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


theorem retentionFits : TagRun.Fits k (z.frame k P) := by
  have h := Nat.le_trans (frameRetention k) (z.frameSize k P)
  unfold retentionWidth at h
  have a := Nat.max_le.mp h
  have b := Nat.max_le.mp a.2
  exact ⟨⟨((z.bind k P).room k (frameWidth k)).wide, b.1, b.2⟩,a.1⟩

def archiveCertificates (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29) :
    let D := z.service k P.guarded rest fallback cmd
    z.conclusionAt k P.guarded (D.certificates (.var 20) (.var 17) baseState.log
      (requestData orig) (.var 27) (requestState orig) baseState.current) := by
  let D := z.service k P.guarded rest fallback cmd
  let Q := z.bind k P.guarded
  let w := z.withJournal k P.guarded
  have room := Q.returns k (frameWidth k) (frameController k)
  have bound : formulaPeak (Session.pairLaw k Term.var) < (z.frame k P.guarded).arity :=
    Nat.lt_of_lt_of_le (framePair k) (z.frameSize k P.guarded)
  have law := Session.certifyAll (D := D) (Δ := []) room.toLoadRoom (z.retentionFits k P.guarded) bound
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig) baseState.current
  have r := law.run (z.guardedFrame k P) (Template.Root.fields k width z.symbol)
    ((w.retained k).opened k)
  exact HistoryRow.apply (Row.history r (Inaccessible.Induction.language k)) (z.preparedAt k P)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
