
import TimeTravelZF.CertificateSessionRelative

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

open Dynamic
variable {slot : Slot 2} {D : Session}
set_option maxHeartbeats 4000000

def contractReturn (room : Return.Room D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (x t z j : Term m)
    (step : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ (D.contract m)))
    (seed : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ (D.active x t z)))
    (miss : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ (D.missed x j)))
    (excluded : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ ((D.numerical x t z j).neg))) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ (D.returning x t z j)) := by
  have rule : Procedure slot [] (.imp (D.contract m) (.imp (D.active x t z) (.imp (D.missed x j) (.imp ((D.numerical x t z j).neg) (D.returning x t z j))))) := by
    refine (.impIntro (.impIntro (.impIntro (.impIntro ?_))))
    exact Session.Relative.respond (a := x) (table := t) (t := z) (j := j) room (.succ (.succ (.succ .zero)))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))
  have r := Template.Row.history (rule.run ok v G) (Inaccessible.Induction.language D.k)
  exact (HistoryRow.apply (HistoryRow.apply (HistoryRow.apply (HistoryRow.apply r step) seed) miss) excluded)

def contractSplit (room : Return.Room D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (x t z j : Term m)
    (step : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ (D.contract m)))
    (seed : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (D.active x t z)))
    (miss : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (D.missed x j)))
    (depart : HistoryRow (Inaccessible.Induction.language D.k) Δ w
      (cons (slot.form σ (D.numerical x t z j)) (G.tail 0)) bottom)
    (back : HistoryRow (Inaccessible.Induction.language D.k) Δ w
      (cons (slot.form σ (D.returning x t z j)) (G.tail 0)) bottom) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) bottom :=
  HistoryRow.apply back.discharge
    (contractReturn room ok v G x t z j step seed miss depart.discharge)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
