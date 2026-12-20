import TimeTravelZF.CertificateServiceBound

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


def runService (room : Service.Space M k (P.slots k d))
    (step : Service.Step (P.slots k d) M k init (P.tickets k d) (P.replies k d) (P.scanner k d)
      (programFor M k init (P.tickets k d) (P.replies k d)))
    (back : Service.Reentry (P.slots k d) M k init (P.tickets k d) (P.replies k d) (P.scanner k d))
    (ok : (P.slots k d).Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (x t z : Term m)
    (seed : HistoryRow (Inaccessible.Induction.language k) Δ (.unary .succ w)
      (cons ((P.slots k d).form (extend σ) (failed M k
        (branchPolicy M k init (P.tickets k d) (P.replies k d)) (rise x) (.var 0))) (G.up.tail 0))
      ((P.slots k d).form (extend σ) (sharedState M k init (P.tickets k d) (P.replies k d) (P.scanner k d)
        (rise x) (rise t) (rise z))))
    (depart : HistoryRow (Inaccessible.Induction.language k) Δ (.unary .succ w)
      (cons ((P.slots k d).form (extend σ) (Service.numerical M k init (P.tickets k d) (P.replies k d) (P.scanner k d)
        (rise x) (rise t) (rise z) (.var 0)))
        (cons ((P.slots k d).form (extend σ) (failed M k
        (branchPolicy M k init (P.tickets k d) (P.replies k d)) (rise x) (.var 0))) (G.up.tail 0))) bottom)
    (body : HistoryRow (Inaccessible.Induction.language k) Δ (.unary .succ (.unary .succ w))
      (P.endScope M k init d σ G x t) bottom) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0) bottom := by
  let F := failed M k (branchPolicy M k init (P.tickets k d) (P.replies k d)) (rise x) (.var 0)
  have valid := (P.slots k d).formulaOk ok v.up F
  let H := G.up.push valid
  have h : Row Δ (.unary .succ w) (H.tail 0) ((P.slots k d).form (extend σ) F) :=
    ⟨_,Assembly.premise (G.up.valid 0) valid⟩
  have start := P.serviceBound M k init d room step back ok v.up H
    (rise x) (rise t) (rise z) (.var 0) seed (h.history _) depart.discharge
  exact P.resume M k init d ok v u x t start body

end Ports
end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
