import TimeTravelZF.CertificateServiceInduction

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
open TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming policyAt → branchPolicy
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → blockCheck

def stopLaw (gt : 3 < slot.arity) (q : Program 2) (x i j : Term n) (A : Formula n) :
    Procedure slot Δ (.imp (Inputs.passes q i x)
      (.imp (.imp A (Internal.lower i j)) (.imp (Inputs.passes q j x).neg A.neg))) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero))) ?_))))
  exact Gates.below (q := q) (i := i) (x := x) gt
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.impElim (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero)))

def segment (room : Space M k slot) (step : Step slot M k init rest fallback scanner cmd)
    (j : Term n)
    (initial : Procedure slot Δ (sharedState M k init rest fallback scanner a table t)) :
    let u := loop M k cmd a t j
    let pass := Inputs.passes (blockCheck k (branchPolicy M k init rest fallback)) j
      (Transfer.Funded.Packed.input M k a)
    Procedure slot Δ (.conj (sharedState M k init rest fallback scanner a table u)
      (.imp pass.neg (Frozen.serve M k u).neg)) := by
  let u := loop M k cmd a t j
  let q := blockCheck k (branchPolicy M k init rest fallback)
  let x := Transfer.Funded.Packed.input M k a
  have run := (iterateCalls (Δ := Δ) room step a table t j).impElim initial
  have last := run.conjLeft
  have accepted : Procedure slot Δ (Inputs.passes q (clock u) x) :=
    last.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft
  exact join room.wide last (((stopLaw room.wide q x (clock u) j (Frozen.serve M k u)).impElim
    accepted).impElim run.conjRight)

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Service
