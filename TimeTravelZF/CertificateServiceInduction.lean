import TimeTravelZF.CertificateServiceStep

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Service
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Transfer.Funded (Model)
open Frozen Frozen.Services
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming state → sharedState, advanced → sharedAdvance, stateSubst → serviceSubst
variable {n k : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {M : Model} {init : Program 1} {rest fallback scanner : Program 3}
variable {a t u v j table : Term n} {cmd : Program 2}
set_option maxHeartbeats 4000000

def iterateCalls (room : Space M k slot) (step : Step slot M k init rest fallback scanner cmd)
    (a table t j₁ : Term n) :
    Procedure slot Δ (loopClaim M cmd k init rest fallback scanner a table t j₁) := by
  let A := loopClaim M cmd k init rest fallback scanner (rise a) (rise table) (rise t) (.var 0)
  have all : Procedure slot Δ (.all A) := by
    refine .induction A (Services.free _ _ _ _ _ _ _ _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (join room.wide (move room.wide (.symm room.wide (replay room.wide room.fields M k cmd a t))
        (.logical (.premise .zero))) (constant room.wide (Slot.floor slot room.wide _)))
    · simp only [A,atSuccessor,claimSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (progress room step (.impElim (.logical (.premise (.succ .zero)))
        (.logical (.premise .zero)))))
  simpa only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero] using
    Procedure.allElim j₁ all

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Service
