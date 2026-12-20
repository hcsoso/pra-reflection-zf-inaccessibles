import TimeTravelZF.CertificateControllerWidth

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

open Inputs Inputs.Archive Inputs.Archive.Links
open TreeScan.Travel.Grid
open Agreement.Track.Batch (noteAt refAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf (note selectedKey)

theorem dispatchSubst {m : Nat} (σ : Fin n → Term m) (q : Program 1) (u : Term n) :
    (dispatch q u).subst σ = dispatch q (u.subst σ) := by
  subst_formulas dispatch callAddress prior awaiting callKey clauses
    selectedKey note noteAt refAt Links.target Links.record Cert.pointer Cert.details Inputs.pick
    Exit.neg Annotation.left Env.get TreeScan.push Exit.pos Script.Scan.hd fst snd

def symbolicGate (gt : 3 < slot.arity) (q : Program 1) (j t b : Term n) :
    Procedure slot Δ (Gates.relates (dispatch q t) (.ternary (test q) j t b)) := by
  have h := checkGate (Δ := Δ) gt q j t b
  dsimp only at h
  rw [dispatchSubst] at h
  exact h

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Service
