import TimeTravelZF.CertificateServiceClock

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

def successorLaw : Formula 2 :=
  Formula.imp (Internal.lower (.var 0) (.var 1))
    (Internal.lower (.unary .succ (.var 0)) (.unary .succ (.var 1)))

def successor (gt : 3 < slot.arity) (h : Procedure slot Δ (Internal.lower t u)) :
    Procedure slot Δ (Internal.lower (.unary .succ t) (.unary .succ u)) := by
  let σ : Fin 2 → Term n := Fin.cases t (Fin.cases u Fin.elim0)
  have small : Slot.formulaPeak successorLaw < 4 := by decide
  have law : Proof [] successorLaw := .impIntro (incBound (.logical (.premise .zero)))
  have r : Procedure slot Δ (successorLaw.subst σ) := .fixed σ law (Nat.lt_of_lt_of_le small gt)
  simp only [successorLaw,Internal.lower,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst] at r
  exact .impElim r h

def renewedClock (room : Space M k slot) (stamp : Procedure slot Δ (.eq (clock t) (fst u)))
    (bound : Procedure slot Δ (Internal.lower (clock v) (clock t))) (a : Term n) :
    Procedure slot Δ (Internal.lower (fst (reopened M k a v)) (.unary .succ (fst u))) := by
  have e : Procedure slot Δ (.eq (fst (reopened M k a v)) (.unary .succ (clock v))) :=
    .first room.fields (.small room.wide (.refl (reopened M k a v)))
  exact .bound room.wide (.symm room.wide e) (.unary room.wide .succ stamp) (successor room.wide bound)

def Reentry (slot : Slot 2) (M : Model) (k : Nat) (init : Program 1)
    (rest fallback scanner : Program 3) :=
  ∀ {m : Nat} {Γ : List (Formula m)} {x y z : Term m},
    Procedure slot Γ (sharedState M k init rest fallback scanner x y z) →
    Procedure slot Γ (awaiting z).neg →
    Procedure slot Γ (checkedRegister M k init rest fallback scanner x y (reopened M k x z))

def reenter (gt : 3 < slot.arity) (back : Reentry slot M k init rest fallback scanner)
    (last : Procedure slot Δ (sharedState M k init rest fallback scanner a table v))
    (stop : Procedure slot Δ (Frozen.serve M k v).neg) :
    Procedure slot Δ (.imp (Frozen.ordinaryCall M k v)
      (checkedRegister M k init rest fallback scanner a table (reopened M k a v))) := by
  refine .impElim (.impElim (.impIntro (.impIntro (.impIntro ?_))) last) stop
  refine back (.logical (.premise (.succ (.succ .zero)))) (.impIntro ?_)
  exact .impElim (.logical (.premise (.succ (.succ .zero))))
    (join gt (.logical (.premise .zero)) (.logical (.premise (.succ .zero))))

def respond (room : Space M k slot)
    (step : Step slot M k init rest fallback scanner (programFor M k init rest fallback))
    (back : Reentry slot M k init rest fallback scanner)
    (initial : Procedure slot Δ (sharedState M k init rest fallback scanner a table t))
    (stamp : Procedure slot Δ (.eq (clock t) (fst u)))
    (miss : Procedure slot Δ (Inputs.passes (blockCheck k (branchPolicy M k init rest fallback))
      j (Transfer.Funded.Packed.input M k a)).neg) :
    Procedure slot Δ (Services.response M k init rest fallback scanner a table u
      (finishAt M k init rest fallback a t j)) := by
  have run := segment room step j initial
  have stop := run.conjRight.impElim miss
  have bound := ((clockBound (Δ := Δ) room step a table t j).impElim initial).conjRight
  have call := reenter room.wide back run.conjLeft stop
  have time := renewedClock room stamp bound a
  refine join room.wide run.conjLeft (.impElim (.impElim (.impIntro (.impIntro (.impIntro ?_))) call) time)
  exact join room.wide (.impElim (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise .zero))) (.logical (.premise (.succ .zero)))

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Service
