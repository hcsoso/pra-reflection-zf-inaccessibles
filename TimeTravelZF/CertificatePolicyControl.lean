import TimeTravelZF.CertificatePolicyContext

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

def endScope (σ : Slots 2 m) (G : Ambient Δ w) (x t : Term m) :=
  (P.slots k d).language.stack (extend (extend σ)) (G.up.up.tail 0)
    (finalContext M k init (P.tickets k d) (P.replies k d) (P.scanner k d) x t)

def launch (ok : (P.slots k d).Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (p : Term m) (src : History.Row m) (labels base aux t z : Term m)
    (seed : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (Frozen.opened M k (P.tickets k d) (P.replies k d) (P.scanner k d)
        p src labels base aux t z)))
    (body : HistoryRow (Inaccessible.Induction.language k) Δ (.unary .succ (.unary .succ w))
      (P.endScope M k (launchQueue k) d σ G (Travel.pair p (contents src labels base aux)) t)
      bottom) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0) bottom := by
  have top := (P.slots k d).fromSeed M k (P.tickets k d) (P.replies k d) (P.scanner k d)
    ok v G (P.room k d) p src labels base aux t z seed
  exact (P.slots k d).finish M k (launchQueue k) (P.tickets k d) (P.replies k d) (P.scanner k d)
    ok v u (P.room k d) (P.fits k d) _ _ top body

def resume (ok : (P.slots k d).Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (x t : Term m)
    (start : HistoryRow (Inaccessible.Induction.language k) Δ (.unary .succ w)
      (cons ((P.slots k d).form (extend σ) (failed M k
        (branchPolicy M k init (P.tickets k d) (P.replies k d)) (rise x) (.var 0))) (G.up.tail 0))
      ((P.slots k d).form (extend σ) (Frozen.Registers.above M k init
        (P.tickets k d) (P.replies k d) (P.scanner k d) (rise x) (rise t) .zero)))
    (body : HistoryRow (Inaccessible.Induction.language k) Δ (.unary .succ (.unary .succ w))
      (P.endScope M k init d σ G x t) bottom) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0) bottom := by
  have top := (P.slots k d).afterFailure M k init (P.tickets k d) (P.replies k d) (P.scanner k d)
    ok v u (P.room k d) (P.fits k d) x t start
  exact (P.slots k d).finish M k init (P.tickets k d) (P.replies k d) (P.scanner k d)
    ok v u (P.room k d) (P.fits k d) x t top body

end Ports

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
