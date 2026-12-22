import TimeTravelZF.CertificateSessionPairLeftOpen
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace PairLeft
open Deduction Deduction.Permanent Deduction.Permanent.Merge
open History History.Generate History.Generate.Command Launch Launch.BankSeed Launch.BankSeed.Numerals
open Batch Batch.Mixed
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (liftCommand liftEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming keyAt → callKey, waitingAt → awaiting, exclude → noSpecial
open Nested.Shelf (selectedKey note levelAt amountAt historyA historyB)
open Travel.Inputs.Annotation (keyDot markDot)
open Travel.Inputs (Annotation.origin)
open Stopping Script.Scan TreeScan.Travel.Grid
variable {k : Nat} {g s q x y r : Term n}

variable {z l A B c C E o : Term n}


open Sequence.Journey (addr)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open Replay.SetReply.Ticket.MobilePair.Left
open Travel.Agreement Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Travel.Inputs Travel.Agreement.ProofTree.Depth.Ledger
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book
open Batch.Supply Inputs.Archive.Links.Cert.Vault.Special
open Agreement.Track.Batch (noteAt refAt)
set_option linter.unusedSimpArgs false in
theorem completeSub {m : Nat} (σ : Fin n → Term m) (g v z x : Term n) :
    (completeAt k (History.header g) (Generate.decode v) z x).subst σ =
    completeAt k (History.header (g.subst σ)) (Generate.decode (v.subst σ)) (z.subst σ) (x.subst σ) := by
  simp only [completeAt,Replay.SetReply.Ticket.MobilePair.Left.readyAt,Formula.subst]
  all_goals simp only [commandGuard,drawOptions,numberSubst,drawGuard,resetGuard,travelGuard,Generate.opcode,Generate.grade,
    Generate.raw,Generate.decode,chargedBody,Target.body,Target.board,Target.pair,Permanent.tag,companions,
    mem,Return.ordinary,Return.tick,Return.history,Return.credit,Return.same,Travel.slot,
    Internal.lower,pair,fst,snd,Script.Scan.nonzeroTerm,Formula.neg,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_one]
  all_goals simp only [order,Replay.SetReply.Ticket.MobilePair.Left.request,resolved,destination,History.returned,payer,marker,indexAt,pastAt,Support.Check.rep,Annotation.frame,note,ProofTree.Context.resume,Seal.Match.pivot,Seal.Records.tick,Seal.Match.markDot,snapshot,Travel.Agreement.image,Replay.SetReply.Ticket.MobilePair.Left.physical,Ledger.timeAt,Ledger.point,Travel.stamp,Travel.history,dots,Supply.archive,Prefix.Check.paged,Prefix.Check.body,Prefix.Check.entries,Travel.mapped,noteAt,refAt,Exit.pos,Annotation.counter,Annotation.origin,Env.nums,Env.packed,Env.extended,Exit.branch,Exit.neg,Travel.plus,lhs,rhs,Batch.Mixed.original,Batch.Mixed.delegate,Batch.ordinary,issueTravel,travelTicket,Command.ticket,
    nine,Command.atIndex,Return.history,Agreement.ProofTree.Depth.Ledger.Facts.pt,Env.get,Env.obj,Script.Scan.hd,Script.Scan.tl,
    Action.tag,numberSubst,parts,charge,Command.pointer,companions,controls,chargedBody,Target.body,Target.pair,
    Series.stage,Series.flag,Series.tapeAt,Series.batchAt,Permanent.roof,roofLabel,Target.board,Permanent.tag,
    afterBirth,enlarged,Permanent.glue,Permanent.arrows,Merge.cap,Merge.output,Merge.image,Reserve.remaining,
    Merge.translated,Merge.count,Travel.size,Permanent.record,raiseAt,
    History.seriesSubst,Travel.fields,firstTape,Merge.dot,Grid.indices,
    Travel.pair,Generate.decode,History.header,Sequence.Journey.addr,addMove,Source.cell,
    Deduction.Target.savedPage,debit,Deduction.Permanent.width,Command.atDot,Return.tick,Term.subst_one,
    Term.subst_zero,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst,fst,snd]
  all_goals rfl

end PairLeft
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
