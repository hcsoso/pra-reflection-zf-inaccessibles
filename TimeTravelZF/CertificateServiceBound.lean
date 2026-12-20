import TimeTravelZF.CertificateServiceFirst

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

open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open Frozen (launchQueue contents)
namespace Ports
variable (P : Ports) (d : Nat)

open TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming state → sharedState, advanced → sharedAdvance, stateSubst → serviceSubst
open Frozen (programFor)

def serviceBound (room : Service.Space M k (P.slots k d))
    (step : Service.Step (P.slots k d) M k init (P.tickets k d) (P.replies k d) (P.scanner k d)
      (programFor M k init (P.tickets k d) (P.replies k d)))
    (back : Service.Reentry (P.slots k d) M k init (P.tickets k d) (P.replies k d) (P.scanner k d))
    (ok : (P.slots k d).Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (x t z j : Term m)
    (seed : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (sharedState M k init (P.tickets k d) (P.replies k d) (P.scanner k d) x t z)))
    (miss : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (failed M k (branchPolicy M k init (P.tickets k d) (P.replies k d)) x j)))
    (excluded : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ ((Service.numerical M k init (P.tickets k d) (P.replies k d) (P.scanner k d) x t z j).neg))) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (Frozen.Registers.above M k init (P.tickets k d) (P.replies k d) (P.scanner k d) x t .zero)) := by
  let F_seed := sharedState M k init (P.tickets k d) (P.replies k d) (P.scanner k d) x t z
  let F_miss := failed M k (branchPolicy M k init (P.tickets k d) (P.replies k d)) x j
  let F_excluded := (Service.numerical M k init (P.tickets k d) (P.replies k d) (P.scanner k d) x t z j).neg
  let target := Frozen.Registers.above M k init (P.tickets k d) (P.replies k d) (P.scanner k d) x t .zero
  have rule : Procedure (P.slots k d) [] (.imp F_seed (.imp F_miss (.imp F_excluded target))) := by
    refine (.impIntro (.impIntro (.impIntro ?_)))
    exact Service.first (a := x) (table := t) (t := z) (j := j) room step back
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))
  have r := Template.Row.history (rule.run ok v G) (Inaccessible.Induction.language k)
  exact (HistoryRow.apply (HistoryRow.apply (HistoryRow.apply r seed) miss) excluded)

end Ports
end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
