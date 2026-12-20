import TimeTravelZF.CertificateReturnRows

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


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register renaming pack → returnWord
open TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect
open Inaccessible.Induction.Transfer.Funded (Model)
variable (M : Model) {k : Nat} {init : Program 1} {rest fallback scanner : Program 3}
variable {Γ : List (Formula m)} {i log labels tape w₀ shelf args vals certs f origin a₀ table t : Term m}
set_option maxHeartbeats 4000000

def putReturn (gt : 3 < slot.arity) (lt : formulaPeak Procedure.fieldSchema < slot.arity)
    (eq : Procedure slot Γ (.eq t (returnWord i log labels tape w₀ shelf args vals certs f origin)))
    (old : Procedure slot Γ (Shared.ready M k init rest fallback scanner a₀ i table log labels tape w₀ shelf args vals certs f origin)) :
    Procedure slot Γ (Shared.state M k init rest fallback scanner a₀ table t) := by
  have top := Procedure.first lt eq
  have pages := Procedure.second lt top
  have data := Procedure.first lt (Procedure.second lt eq)
  have ctx := Procedure.second lt data
  have more := Procedure.second lt (Procedure.second lt eq)
  have args₀ := Procedure.first lt more
  have rest₀ := Procedure.second lt more
  have dest := Procedure.second lt rest₀
  unfold Shared.state at ⊢
  rw [← Shared.inst] at old ⊢
  refine Procedure.transport (Shared.schema M k init rest fallback scanner) gt ?_ old
  exact Procedure.consEq (Procedure.symm gt (Procedure.first lt top)) (Procedure.consEq (Procedure.symm gt (Procedure.first lt pages)) (Procedure.consEq (Procedure.symm gt (Procedure.second lt pages)) (Procedure.consEq (Procedure.symm gt (Procedure.first lt data))
    (Procedure.consEq (Procedure.symm gt (Procedure.first lt ctx)) (Procedure.consEq (Procedure.symm gt (Procedure.second lt ctx)) (Procedure.consEq (Procedure.symm gt (Procedure.first lt args₀))
    (Procedure.consEq (Procedure.symm gt (Procedure.second lt args₀)) (Procedure.consEq (Procedure.symm gt (Procedure.first lt rest₀)) (Procedure.consEq (Procedure.symm gt (Procedure.first lt dest))
    (Procedure.consEq (Procedure.symm gt (Procedure.second lt dest)) (Procedure.consEq (.small gt (.refl _)) (Procedure.consEq (.small gt (.refl _)) (fun j => Fin.elim0 j)))))))))))))

def takeReturn (gt : 3 < slot.arity) (lt : formulaPeak Procedure.fieldSchema < slot.arity)
    (eq : Procedure slot Γ (.eq t (returnWord i log labels tape w₀ shelf args vals certs f origin)))
    (old : Procedure slot Γ (Shared.state M k init rest fallback scanner a₀ table t)) :
    Procedure slot Γ (Shared.ready M k init rest fallback scanner a₀ i table log labels tape w₀ shelf args vals certs f origin) := by
  have top := Procedure.first lt eq
  have pages := Procedure.second lt top
  have data := Procedure.first lt (Procedure.second lt eq)
  have ctx := Procedure.second lt data
  have more := Procedure.second lt (Procedure.second lt eq)
  have args₀ := Procedure.first lt more
  have rest₀ := Procedure.second lt more
  have dest := Procedure.second lt rest₀
  unfold Shared.state at old
  rw [← Shared.inst] at old ⊢
  refine Procedure.transport (Shared.schema M k init rest fallback scanner) gt ?_ old
  exact Procedure.consEq (Procedure.first lt top) (Procedure.consEq (Procedure.first lt pages) (Procedure.consEq (Procedure.second lt pages) (Procedure.consEq (Procedure.first lt data)
    (Procedure.consEq (Procedure.first lt ctx) (Procedure.consEq (Procedure.second lt ctx) (Procedure.consEq (Procedure.first lt args₀)
    (Procedure.consEq (Procedure.second lt args₀) (Procedure.consEq (Procedure.first lt rest₀) (Procedure.consEq (Procedure.first lt dest)
    (Procedure.consEq (Procedure.second lt dest) (Procedure.consEq (.small gt (.refl _)) (Procedure.consEq (.small gt (.refl _)) (fun j => Fin.elim0 j)))))))))))))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
