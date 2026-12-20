import TimeTravelZF.CertificatePolicyMaximum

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

def actual (x t : Term m) :=
  checkedRegister M k init rest fallback scanner (rise x) (rise t) (.var 0)

theorem upActual (x t : Term m) :
    upR (actual M k init rest fallback scanner x t) =
      actual M k init rest fallback scanner (rise x) (rise t) := by
  unfold upR actual
  rw [← Formula.subst_var ((_ : Formula (m+1)).rename _),Formula.subst_rename,registerSubst]
  have r (z : Term m) :
      (rise z).subst (Term.var ∘ (Fin.cases 0 (fun i : Fin m => i.succ.succ))) =
        rise (rise z) := by
    unfold rise
    rw [Term.subst_rename,← Term.subst_var ((z.rename _).rename _),
      Term.subst_rename,Term.subst_rename]
    rfl
  rw [r,r]
  rfl

theorem maxActual (x t : Term m) :
    Register.maximum (actual M k init rest fallback scanner x t) =
      Frozen.Registers.maximum M k init rest fallback scanner x t := by
  unfold Register.maximum Register.last
  rw [upActual]
  rfl

def actualSound (x t : Term m) :
    ArithmeticRow [] (Register.sound (actual M k init rest fallback scanner x t)
      (prefixTest k (branchPolicy M k init rest fallback)) (Packed.input M k x)) := by
  have e : rise (Packed.input M k x) = Packed.input M k (rise x) := by
    unfold Packed.input
    rw [Restart.Cutoff.rootRise]
    simp only [rise,Term.rename_unary]
  unfold Register.sound
  rw [e]
  refine .allIntro (.impIntro ?_)
  let R := actual M k init rest fallback scanner x t
  have h : ArithmeticRow [R] R := .logical (.premise .zero)
  iterate 5 replace h := ArithmeticRow.conjLeft h
  exact h

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
