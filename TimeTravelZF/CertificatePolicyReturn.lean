import TimeTravelZF.CertificatePolicyOffer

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

def consequence (C : Formula (m+1)) (A : Formula m) :
    ArithmeticRow [] (.imp (.all (.imp C A.weaken)) (.imp (.ex C) A)) := by
  let F := Formula.imp C A.weaken
  refine .impIntro (.impIntro (.exElim (.logical (.premise .zero)) ?_))
  have d : ArithmeticRow (C :: [Formula.ex C,Formula.all F].map Formula.weaken)
      (Formula.all F).weaken := .logical (.premise (.succ (.succ .zero)))
  have e := ArithmeticRow.allElim (.var 0) d
  change ArithmeticRow _ ((F.rename (Fin.cases 0 (fun i => i.succ.succ))).instantiate (.var 0)) at e
  rw [Formula.open_fresh] at e
  exact e.impElim (.logical (.premise .zero))

def afterFailure (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (room : Room k slot) (compat : slot.Compatible (Inaccessible.Induction.language k))
    (x t : Term m)
    (body : HistoryRow (Inaccessible.Induction.language k) Δ (.unary .succ w)
      (cons (slot.form (extend σ) (failed M k (branchPolicy M k init rest fallback)
        (rise x) (.var 0))) (G.up.tail 0))
      (slot.form (extend σ) (Frozen.Registers.above M k init rest fallback scanner
        (rise x) (rise t) .zero))) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (slot.form σ (Frozen.Registers.above M k init rest fallback scanner x t .zero)) := by
  let C := failed M k (branchPolicy M k init rest fallback) (rise x) (.var 0)
  let A := Frozen.Registers.above M k init rest fallback scanner x t .zero
  have e : A.weaken = Frozen.Registers.above M k init rest fallback scanner
      (rise x) (rise t) .zero := by
    unfold A
    rw [Frozen.Registers.liftAbove]
    simp only [rise,Term.rename_zero]
  rw [← e] at body
  have all := slot.universal (L := Inaccessible.Induction.language k) ok v u []
    (B := .imp C A.weaken) body.discharge
  let rule := Procedure.small (slot := slot) room.wide (consequence C A)
  exact HistoryRow.apply (HistoryRow.apply (Row.history (rule.run ok v G) _) all)
    (slot.branchStop M k init rest fallback ok v u room compat x)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
