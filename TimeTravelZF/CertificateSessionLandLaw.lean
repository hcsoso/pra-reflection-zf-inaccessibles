import TimeTravelZF.CertificateSessionLanding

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
set_option maxHeartbeats 1300000

namespace Landing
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


theorem callForm (t : Term n) :
    Session.call t = Travel.pair (.unary .succ (.numeral 2))
      (Travel.pair (fst (snd (snd (clauses t)))) (Travel.pair
        (Travel.pair (fst (fst (clauses t))) (fst (snd (clauses t))))
        (Travel.pair (fst (papers t)) (snd (snd (localData t)))))) := rfl

theorem lawSub (k : Nat) (σ : Fin 5 → Term n) :
    (law k Term.var).subst σ = law k σ := by
  simp only [law,source,rowsAt,negative,landedAt,Formula.subst,guardSub,Term.subst]
  (subst_formulas Nested.Shelf.valid Travel.mem Exit.neg Travel.size Internal.lower)
  all_goals simp only [ticket,clock,papers,clauses,localData,callForm,Generate.decode,
    Insertion.callRow,History.returned,Merge.output,Travel.fields,Merge.dot,Grid.indices,
    firstTape,addMove,Action.tag,Source.cell,Sequence.Journey.addr,callKey,selectedKey,Nested.Shelf.note,
    Agreement.Track.Batch.noteAt,Travel.Inputs.Annotation.origin,keyDot,markDot,
    Nested.Shelf.saved,Nested.Shelf.levelAt,Nested.Shelf.first,Nested.Shelf.second,amountAt,historyA,historyB,
    Inputs.Archive.Links.Cert.pointer,Inputs.Archive.Links.Cert.details,hd,
    History.header,Travel.pair,fst,snd,Term.subst_binary,Term.subst_ternary,Term.subst_unary,
    Term.subst,numberSubst]
  (subst_formulas Inputs.pick Exit.neg)
  all_goals rfl

def instanceAt (bound : Slot.formulaPeak (law k Term.var) < slot.arity)
    (σ : Fin 5 → Term n) : Procedure slot Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof k) bound


end Landing

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
