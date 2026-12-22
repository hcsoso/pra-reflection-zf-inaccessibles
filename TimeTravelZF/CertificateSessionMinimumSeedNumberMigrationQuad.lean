import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationProof
import TimeTravelZF.CertificateSessionMinimumSeedNumberAgreeValues
import TimeTravelZF.CertificateSessionMinimumSeedNumberAgreePaired
import TimeTravelZF.CertificateSessionMinimumStandard

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 1600000

namespace Session
variable {D : Session}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofTicket)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → queueBranch
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


open History History.Generate History.Generate.Command
open Script.Scan TreeScan.Travel.Grid TreeScan.Travel.Agreement TreeScan.Travel.Agreement.ProofTree Stopping
open Inputs Inputs.Archive Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected
variable {i g b l r sz : Term n} {selector rest back : Program 3}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofEq)
open TagChoice (pairOrder)
variable {tags : List Nat}

variable {f reply minF minR : Program 3}
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register renaming pack → returnWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)
variable {k : Nat} {p : Program 2} {leaf : Program 3}

open Lowering
open TreeScan.Library.Encode (val)
open Source.Quote (num form)
open TimeTravelZF.Inaccessible.Induction.Transfer
open ScanTable.FixedLookup.NumberGate (args)
namespace NumberSite

open Arithmetic.Certificate
open Migration
namespace Fabric
variable {x y z c h r l o w : Term n}
set_option maxHeartbeats 600000

open DynamicSite (headAt body subtree)
open Migration.Clause (useClause)
variable {N p₀ b₀ log labels tape : Term n}
variable {σ : Fin 7 → Term n}
set_option linter.unusedSimpArgs false

open Pattern (Slots)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Switch
open DynamicSite (model)
open Template (HistoryRow)
open Scan Assembly
variable {S T : Slot 2} {s t : DynamicSite}
variable {L : HistoryInduction.Language} {Γ : List (Formula 2)} {W G : Term 2}
variable {p q : Triple 2} {gt : 3 < d}
namespace Step
namespace AuxFold.Runtime
open Stopping Coding
open Pattern (eval numeralEval consEval)
variable {A B : DynamicSite} {X V Y C : Nat}
namespace Quad
variable {S : Slot 0} {τ : Fin 4 → Nat} {a b c : Nat} {x y z : Term 4}

abbrev at4 (S : Slot 0) (τ : Fin 4 → Nat) (x : Term 4) (a : Nat) := Computes S ρ τ x a

theorem lit4 (x : Term 4) (lt : Slot.peak (Test.term x) < S.arity) :
    at4 S τ x (Pattern.eval τ x) := Computes.fixed _ lt _

theorem pair (lt : 4 < S.arity) (l : at4 S τ x a) (r : at4 S τ y b) :
    at4 S τ (Travel.pair x y) (Coding.pair a b) := by
  have e := Computes.fixed (ρ := ρ) (S := S) .pairCode
    (Nat.lt_of_le_of_lt (by decide) lt) (Stopping.two a b)
  rw [eval_pairCode] at e
  exact Computes.app (by decide) _ _ e (Fin.cases l (Fin.cases r (fun j => Fin.elim0 j)))

theorem node (lt : 4 < S.arity) (l : at4 S τ x a) (r : at4 S τ y b) :
    at4 S τ (.binary .nodeCode x y) (Coding.node a b) := by
  have e := Computes.fixed (ρ := ρ) (S := S) .nodeCode
    (Nat.lt_of_le_of_lt (by decide) lt) (Stopping.two a b)
  rw [eval_nodeCode] at e
  exact Computes.app (by decide) _ _ e (Fin.cases l (Fin.cases r (fun j => Fin.elim0 j)))

theorem zero : at4 S τ .zero 0 :=
  Computes.app (f := .zero 0) (by decide) _ Fin.elim0
    ⟨.zero 0,numeralEval _ _,rfl⟩ (fun i => Fin.elim0 i)

theorem numeral (j : Nat) : at4 S τ (.numeral j) j := by
  induction j with
  | zero => exact zero
  | succ j ih =>
    exact Computes.app (f := .succ) (by decide) _ (oneArg j)
      ⟨.succ,numeralEval _ _,rfl⟩ (Fin.cases ih (fun i => Fin.elim0 i))

theorem tagged (j : Nat) (lt : 4 < S.arity) (l : at4 S τ x a) :
    at4 S τ (tagTerm j x) (Coding.node j a) := node lt (numeral j) l

theorem call {p f : Program 3} (e : S.code p = lit f)
    (l : at4 S τ x a) (r : at4 S τ y b) (v : at4 S τ z c) :
    at4 S τ (.ternary p x y z) (f.eval (Terms.assignment a b c)) := by
  have h : Runs ρ (S.code p) (Terms.assignment a b c) (f.eval (Terms.assignment a b c)) := by
    rw [e]
    exact ⟨f,numeralEval _ _,rfl⟩
  exact Computes.app (by decide) _ _ h
    (Fin.cases l (Fin.cases r (Fin.cases v (fun i => Fin.elim0 i))))

theorem root (cap : Budget d) {f l r : Term 4}
    (hf : at4 (pin d A B) (fields4 X V Y C) f a)
    (hl : at4 (pin d A B) (fields4 X V Y C) l b)
    (hr : at4 (pin d A B) (fields4 X V Y C) r c) :
    at4 (pin d A B) (fields4 X V Y C) (Migration.root (.var 1) f (.var 2) (.var 3) l r)
      (mk V a Y C b c) := by
  have u : at4 (pin d A B) (fields4 X V Y C) (Cert.pointer (.var 3)) (pointer C) :=
    lit4 _ cap.point
  exact node cap.large (pair cap.large hf (pair cap.large (Computes.var 2)
    (pair cap.large (Computes.var 1) u))) (pair cap.large hl hr)

end Quad
end AuxFold.Runtime
end Step
end Fabric
end NumberSite

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded


