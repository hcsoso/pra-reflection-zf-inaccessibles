import TimeTravelZF.CertificatePolicyReturn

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

open Inaccessible.Deduction.Permanent.Merge.Reserve
open TreeScan
open Frozen (launchQueue contents)

def fromSeed (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (room : Room k slot) (p : Term m) (src : History.Row m) (labels base aux t z : Term m)
    (seed : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (slot.form σ (Frozen.opened M k rest fallback scanner p src labels base aux t z))) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (slot.form σ (Frozen.Registers.above M k (launchQueue k) rest fallback scanner
        (Travel.pair p (contents src labels base aux)) t .zero)) := by
  let x := Travel.pair p (contents src labels base aux)
  let O := Frozen.opened M k rest fallback scanner p src labels base aux t z
  let R := checkedRegister M k (launchQueue k) rest fallback scanner x t z
  have project : ArithmeticRow [] (.imp O R) :=
    .impIntro (.conjRight (.conjRight (.logical (.premise .zero))))
  have r := (Procedure.small room.wide project).run ok v G
  exact slot.firstBound M k (launchQueue k) rest fallback scanner ok v G room x t z
    (HistoryRow.apply (Row.history r _) seed)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
