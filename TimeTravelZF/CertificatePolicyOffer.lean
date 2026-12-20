import TimeTravelZF.CertificatePolicyPorts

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

open TreeScan

def floorSchema : Formula 1 := Internal.lower (.var 0) .zero

def floorProof : Proof [] floorSchema := withinOf (zeroAdd _)

theorem floorSmall : formulaPeak floorSchema < 4 := by decide

def floor (gt : 3 < slot.arity) (x : Term m) {Γ : List (Formula m)} :
    Procedure slot Γ (Internal.lower x .zero) := by
  let f : Fin 1 → Term m := Fin.cases x Fin.elim0
  have d : Procedure slot Γ (floorSchema.subst f) :=
    .fixed f floorProof (Nat.lt_of_lt_of_le floorSmall gt)
  simp only [floorSchema,Formula.subst,Internal.lower,Term.subst_binary,Term.subst_zero,Term.subst] at d
  exact d

def offer (gt : 3 < slot.arity) (x t z : Term m) :
    Procedure slot [] (.imp (checkedRegister M k init rest fallback scanner x t z)
      (Frozen.Registers.above M k init rest fallback scanner x t .zero)) := by
  refine .impIntro (.introduce gt z ?_)
  simp only [Formula.instantiate,Frozen.Registers.subWitness,dropRise,Term.subst,Fin.cases_zero]
  exact join gt (.logical (.premise .zero)) (slot.floor gt _)

def firstBound (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (room : Room k slot) (x t z : Term m)
    (reg : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (slot.form σ (checkedRegister M k init rest fallback scanner x t z))) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (slot.form σ (Frozen.Registers.above M k init rest fallback scanner x t .zero)) :=
  HistoryRow.apply (Row.history ((slot.offer M k init rest fallback scanner room.wide x t z).run ok v G) _) reg

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
