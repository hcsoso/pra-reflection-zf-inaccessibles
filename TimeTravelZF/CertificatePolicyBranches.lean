import TimeTravelZF.CertificatePolicyBoth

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

def branchStop (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (room : Room k slot) (compat : slot.Compatible (Inaccessible.Induction.language k))
    (x : Term m) :
    let pol := branchPolicy M k init rest fallback
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (slot.form σ (.ex (failed M k pol (rise x) (.var 0)))) := by
  let pol := branchPolicy M k init rest fallback
  let c := Term.unary (Packed.fuel M k) x
  let q := block k pol (Launch.amount c) (Packed.input M k x)
  have stop := slot.transferTI ok compat v u q.raw (q.valid _ room.wide)
  let pass := unbounded (Δ := []) room pol c x
  have hit : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (slot.form σ (Restart.Cutoff.failure k pol (Packed.input M k x))) :=
    HistoryRow.apply stop (Row.history (pass.run ok v G) _)
  have eq : rise (Packed.input M k x) = Packed.input M k (rise x) := by
    unfold Packed.input
    rw [Restart.Cutoff.rootRise]
    simp only [rise,Term.rename_unary]
  unfold Restart.Cutoff.failure at hit
  rw [eq] at hit
  exact hit

def refuteBranches (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (room : Room k slot) (compat : slot.Compatible (Inaccessible.Induction.language k))
    (x t : Term m)
    (top : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (slot.form σ (Frozen.Registers.above M k init rest fallback scanner x t .zero)))
    (body : HistoryRow (Inaccessible.Induction.language k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (upR
        (Frozen.Registers.finalAt M k init rest fallback scanner (rise x) (rise t) (.var 0))))
        (cons (slot.form (extend (extend σ))
          (failed M k (branchPolicy M k init rest fallback) (rise x) (.var 0)).weaken)
          (G.up.up.tail 0))) bottom) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0) bottom := by
  have first := slot.branchStop M k init rest fallback ok v u room compat x
  have second := HistoryRow.apply
    (slot.frozenMaximum M k init rest fallback scanner ok v u room compat x t) top
  exact slot.withBoth ok room.wide v u first second body

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
