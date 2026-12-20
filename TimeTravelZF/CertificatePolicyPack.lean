import TimeTravelZF.CertificatePolicyFields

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


open TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry renaming branchAt → checkedBranch, inst → branchInst, schema → branchSchema, register → checkedRegister
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Branch renaming pack → registerWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay renaming pack → replayWord
open Inaccessible.Induction.Transfer.Funded (Model)
variable (M : Model) {k : Nat} {init : Program 1} {rest fallback scanner : Program 3}
variable {Γ : List (Formula m)} {x i t pc log labels tape w₀ shelf ctx xs cs u a₀ : Term m}
set_option maxHeartbeats 4000000
def put (gt : 3 < slot.arity) (lt : formulaPeak Procedure.fieldSchema < slot.arity)
    (eq : Procedure slot Γ (.eq u (registerWord i tape (replayWord pc x log labels w₀ shelf ctx xs cs))))
    (ok : Procedure slot Γ (checkedBranch M k init rest fallback scanner a₀ i t pc x log labels tape w₀ shelf ctx xs cs)) :
    Procedure slot Γ (checkedRegister M k init rest fallback scanner a₀ t u) := by
  have body := Procedure.second lt (Procedure.second lt eq)
  have branch := Procedure.second lt (Procedure.second lt body)
  have addr := Procedure.first lt branch
  have frame := Procedure.second lt branch
  have pairIn := Procedure.first lt (Procedure.second lt frame)
  have certs := Procedure.second lt (Procedure.second lt frame)
  have pages := Procedure.second lt certs
  unfold checkedRegister at ⊢
  dsimp only at ⊢
  rw [← branchInst] at ok ⊢
  refine Procedure.transport (branchSchema M k init rest fallback scanner) gt ?_ ok
  exact Procedure.consEq (.small gt (.refl _)) (Procedure.consEq (Procedure.symm gt (Procedure.first lt eq)) (Procedure.consEq (.small gt (.refl _))
    (Procedure.consEq (Procedure.symm gt (Procedure.first lt addr)) (Procedure.consEq (Procedure.symm gt (Procedure.second lt addr)) (Procedure.consEq (Procedure.symm gt (Procedure.first lt pages))
    (Procedure.consEq (Procedure.symm gt (Procedure.first lt body)) (Procedure.consEq (Procedure.symm gt (Procedure.first lt (Procedure.second lt eq))) (Procedure.consEq (Procedure.symm gt (Procedure.first lt frame))
    (Procedure.consEq (Procedure.symm gt (Procedure.second lt pages)) (Procedure.consEq (Procedure.symm gt (Procedure.first lt pairIn)) (Procedure.consEq (Procedure.symm gt (Procedure.second lt pairIn))
    (Procedure.consEq (Procedure.symm gt (Procedure.first lt certs)) (fun j => Fin.elim0 j)))))))))))))

def take (gt : 3 < slot.arity) (lt : formulaPeak Procedure.fieldSchema < slot.arity)
    (eq : Procedure slot Γ (.eq u (registerWord i tape (replayWord pc x log labels w₀ shelf ctx xs cs))))
    (ok : Procedure slot Γ (checkedRegister M k init rest fallback scanner a₀ t u)) :
    Procedure slot Γ (checkedBranch M k init rest fallback scanner a₀ i t pc x log labels tape w₀ shelf ctx xs cs) := by
  have body := Procedure.second lt (Procedure.second lt eq)
  have branch := Procedure.second lt (Procedure.second lt body)
  have addr := Procedure.first lt branch
  have frame := Procedure.second lt branch
  have pairIn := Procedure.first lt (Procedure.second lt frame)
  have certs := Procedure.second lt (Procedure.second lt frame)
  have pages := Procedure.second lt certs
  unfold checkedRegister at ok
  dsimp only at ok
  rw [← branchInst] at ok ⊢
  refine Procedure.transport (branchSchema M k init rest fallback scanner) gt ?_ ok
  exact Procedure.consEq (.small gt (.refl _)) (Procedure.consEq (Procedure.first lt eq) (Procedure.consEq (.small gt (.refl _))
    (Procedure.consEq (Procedure.first lt addr) (Procedure.consEq (Procedure.second lt addr) (Procedure.consEq (Procedure.first lt pages)
    (Procedure.consEq (Procedure.first lt body) (Procedure.consEq (Procedure.first lt (Procedure.second lt eq)) (Procedure.consEq (Procedure.first lt frame)
    (Procedure.consEq (Procedure.second lt pages) (Procedure.consEq (Procedure.first lt pairIn) (Procedure.consEq (Procedure.second lt pairIn)
    (Procedure.consEq (Procedure.first lt certs) (fun j => Fin.elim0 j)))))))))))))
end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
