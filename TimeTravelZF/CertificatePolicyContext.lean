import TimeTravelZF.CertificatePolicySeed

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


open TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry renaming register → checkedRegister, advanced → advancedAt
open TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming policyAt → branchPolicy
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → prefixTest
open TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry (registerSubst)
open Inaccessible.Induction.Transfer.Funded (Model Packed.input Packed.fuel)
open Inaccessible.Induction.Countdown renaming lifted → upR
open TreeScan.Travel
variable (M : Model) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
set_option maxHeartbeats 4000000

open Frozen.Registers (finalAt missedAt)

theorem upFinal (x t : Term m) :
    upR (finalAt M k init rest fallback scanner (rise x) (rise t) (.var 0)) =
      finalAt M k init rest fallback scanner (rise (rise x)) (rise (rise t)) (.var 0) := by
  have e := Frozen.Registers.liftMax (M := M) (k := k) (init := init) (rest := rest)
    (fallback := fallback) (scanner := scanner) x t
  exact Formula.ex.inj (Formula.imp.inj e).1

theorem upFailure (x : Term m) :
    (failed M k (branchPolicy M k init rest fallback) (rise x) (.var 0)).weaken =
      missedAt M k init rest fallback (.var 1) (rise (rise x)) := by
  unfold failed missedAt
  simp only [Formula.weaken,Formula.neg,Formula.rename,Inputs.passes,Inputs.bad,
    Term.rename_binary,Term.rename_zero,Term.rename]
  have e : rise (Packed.input M k (rise x)) = Packed.input M k (rise (rise x)) := by
    unfold Packed.input
    rw [Restart.Cutoff.rootRise]
    simp only [rise,Term.rename_unary]
  unfold rise at e ⊢
  rw [e]
  rfl

def finalContext (x t : Term m) : List (Formula (m+2)) :=
  [finalAt M k init rest fallback scanner (rise (rise x)) (rise (rise t)) (.var 0),
   missedAt M k init rest fallback (.var 1) (rise (rise x))]

def finish (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (room : Room k slot) (compat : slot.Compatible (Inaccessible.Induction.language k))
    (x t : Term m)
    (top : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (slot.form σ (Frozen.Registers.above M k init rest fallback scanner x t .zero)))
    (body : HistoryRow (Inaccessible.Induction.language k) Δ (.unary .succ (.unary .succ w))
      (slot.language.stack (extend (extend σ)) (G.up.up.tail 0)
        (finalContext M k init rest fallback scanner x t)) bottom) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0) bottom := by
  refine slot.refuteBranches M k init rest fallback scanner ok v u room compat x t top ?_
  rw [upFinal,upFailure]
  exact body

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
