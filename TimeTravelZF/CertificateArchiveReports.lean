import TimeTravelZF.CertificateSessionReports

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
set_option maxHeartbeats 450000
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (twin rebuilt)
open Template (HistoryRow Row)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Synthesis renaming request → requestWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register renaming pack → returnWord
open Dynamic TreeScan.Travel


def service (rest fallback : Program 3) (cmd : Program 2) : Session :=
  ⟨k, z.cost k P, z.siteAtFrame k P, z.ordinaryAtFrame k P, Frozen.requestInit,
    rest, fallback, z.scanAt k P, cmd⟩

def requestData (orig : Term 29) :=
  let s := baseState
  let ctx := twin (Exit.neg s.body) s.body
  let cs := twin (rebuilt s.frame s.body s.payload s.receiverTree) s.argumentTree
  requestWord ctx cs s.body s.log (.var 19) orig

def requestState (orig : Term 29) :=
  let s := baseState
  let ctx := twin (Exit.neg s.body) s.body
  let vs := twin s.payload s.argument
  let cs := twin (rebuilt s.frame s.body s.payload s.receiverTree) s.argumentTree
  returnWord .zero s.log (.var 17) (.var 18) s.frame (.var 19) ctx vs cs s.body orig

def requestInput (orig : Term 29) :=
  Restart.payload (.var 20) baseState.current (.var 17) (TreeScan.Travel.pair baseState.log (requestData orig))

theorem initService (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29) :
    z.initialReturn k P rest fallback orig =
      (z.service k P rest fallback cmd).active (requestInput orig) (.var 27) (requestState orig) := rfl

def archiveReports (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29) :
    let D := z.service k P.guarded rest fallback cmd
    z.conclusionAt k P.guarded (D.reports (.var 20) (.var 17) baseState.log
      (requestData orig) (.var 27) (requestState orig) baseState.current) := by
  let D := z.service k P.guarded rest fallback cmd
  let Q := z.bind k P.guarded
  let w := z.withJournal k P.guarded
  have room := Q.returns k (frameWidth k) (frameController k)
  have bound : formulaPeak (Session.pairLaw k Term.var) < (z.frame k P.guarded).arity :=
    Nat.lt_of_lt_of_le (framePair k) (z.frameSize k P.guarded)
  have law := Session.identifyAll (D := D) (Δ := []) room.toLoadRoom bound
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig) baseState.current
  have r := law.run (z.guardedFrame k P) (Template.Root.fields k width z.symbol)
    ((w.retained k).opened k)
  exact HistoryRow.apply (Row.history r (Inaccessible.Induction.language k)) (z.preparedAt k P)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
