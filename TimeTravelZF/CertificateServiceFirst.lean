import TimeTravelZF.CertificateServiceResponse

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
open TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry renaming register → checkedRegister, advanced → advancedAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming keyAt → callKey, waitingAt → awaiting, exclude → noSpecial
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Branch renaming restart → reopened

def numerical (M : Model) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a table t j : Term n) :=
  let z := finishAt M k init rest fallback a t j
  Formula.conj (sharedState M k init rest fallback scanner a table z)
    (Frozen.ordinaryCall M k z).neg

def forceCall {A B : Formula n} (gt : 3 < slot.arity) (h : Procedure slot Δ A)
    (r : Procedure slot Δ (Formula.conj A B.neg).neg) : Procedure slot Δ B :=
  .impElim (.impElim (.small gt (.impIntro (.impIntro
    (.impElim (.peirce (B := .falsum)) (.impIntro (.absurd
      (.impElim (.logical (.premise (.succ .zero)))
        (.conjIntro (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero)))))))))) h) r

def first (room : Space M k slot)
    (step : Step slot M k init rest fallback scanner (programFor M k init rest fallback))
    (back : Reentry slot M k init rest fallback scanner)
    (initial : Procedure slot Δ (sharedState M k init rest fallback scanner a table t))
    (miss : Procedure slot Δ (Inputs.passes (blockCheck k (branchPolicy M k init rest fallback))
      j (Transfer.Funded.Packed.input M k a)).neg)
    (excluded : Procedure slot Δ (numerical M k init rest fallback scanner a table t j).neg) :
    Procedure slot Δ (Frozen.Registers.above M k init rest fallback scanner a table .zero) := by
  have answer := respond (u := fst t) room step back initial (.small room.wide (.refl _)) miss
  let z := finishAt M k init rest fallback a t j
  have call := forceCall (B := Frozen.ordinaryCall M k z) room.wide answer.conjLeft excluded
  have reg := (answer.conjRight.impElim call).conjLeft
  refine .introduce room.wide (reopened M k a z) ?_
  simp only [Formula.instantiate,Frozen.Registers.subWitness,dropRise,Term.subst,Fin.cases_zero]
  exact join room.wide reg (slot.floor room.wide _)

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Service
