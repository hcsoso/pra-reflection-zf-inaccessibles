import TimeTravelZF.CertificatePolicyOrdinary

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



open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open Inaccessible.Induction.Transfer.Funded (Model)
open Frozen (launchQueue contents stored)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → branchWord

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming Base → StartData, ordinaryAt → seedAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Travel.Reindex (compiledTable)

namespace Ports
variable (P : Ports) (k : Nat)

def launchLimit (k : Nat) :=
  max (threshold k) (max (formulaPeak (restoreSchema k) + 1) (formulaPeak Entries.maskSchema + 1))

theorem loadRoom {d : Nat} (h : launchLimit k ≤ d) : InputRoom k (P.slots k d) := by
  have e : threshold k ≤ d := Nat.le_trans (Nat.le_max_left _ _) h
  refine ⟨⟨P.seedRoom k e,?_⟩,?_⟩ <;> simp only [slots,launchLimit] at * <;> omega

def fromOrdinary {d : Nat} (h : launchLimit k ≤ d)
    (ok : (P.slots k d).Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (M : Model) (Γ : List (Formula m))
    (p : Term m) (src : History.Row m) (labels tape pc x w₀ : Term m) (B : StartData m)
    (row : Procedure (P.slots k d) Γ (seedAt M (P.scanner k d) k p src labels tape pc x w₀ B))
    (sites : Procedure (P.slots k d) Γ (oldSites (Frozen.admitted M k) B.log))
    (body : HistoryRow (Inaccessible.Induction.language k) Δ (.unary .succ (.unary .succ w))
      (P.endScope M k (launchQueue k) d σ ((P.slots k d).stack ok v G Γ)
        (Travel.pair p (contents src labels B.log (branchWord pc x w₀ B.ctx B.xs B.cs B.log B.shelf)))
        (compiledTable (M.program k) p)) bottom) :
    HistoryRow (Inaccessible.Induction.language k) Δ w
      ((P.slots k d).language.stack σ (G.tail 0) Γ) bottom := by
  have e := (P.slots k d).stackEq ok v G Γ
  let start := ordinarySeed (P.loadRoom k h) (P.tickets k d) (P.replies k d) row sites
  have seed := Row.history (start.run ok v G) (Inaccessible.Induction.language k)
  rw [← e]
  exact P.launch M k d ok v ((P.slots k d).stackFull ok v u Γ) p src labels B.log _ _
    (Frozen.initialWord pc x B.log labels tape w₀ B.shelf B.ctx B.xs B.cs) (by rw [e]; exact seed) body

end Ports

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
