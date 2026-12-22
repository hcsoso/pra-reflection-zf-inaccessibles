import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationNumeric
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
namespace AuxFold.Numeric
open Stopping Coding
open Pattern (eval numeralEval consEval)
open TupleCode (binaryEval)
open Agree.Leaf (integerAt)
open SeedDescent.DepthFold (six)
variable {ρ : Fin n → Nat} {m i x : Term n} {X A B : Nat}

theorem carry {r : Nat} {σ : Fin r → Nat} {p : Term r}
    (e : Pattern.eval ρ x = Pattern.eval σ p) (h : Works σ p X A B) : Works ρ x X A B := by
  unfold Works Runs at h ⊢
  simp only [fst,snd,GroupCode.unaryEval,e] at h ⊢
  exact h

theorem via {v : Term 6} {τ : Fin 6 → Term n} (e : Proof [] (.eq x (v.subst τ)))
    (h : Works (fun j => Pattern.eval ρ (τ j)) v X A B) : Works ρ x X A B :=
  carry ((Pattern.Standard.closed e ρ).trans (Pattern.Standard.subst ρ τ v)) h

theorem changeInput {f : Program 2} (e : Pattern.eval ρ x = Pattern.eval ρ y)
    (h : Works ρ (SeedDescent.DepthFold.run f m i y) X A B) :
    Works ρ (SeedDescent.DepthFold.run f m i x) X A B := by
  refine worksEq ?_ h
  simp only [SeedDescent.DepthFold.run,WidthScan.key,WidthScan.reserve,Travel.pair,Travel.plus,
    binaryEval,e]

theorem tagEval (j : Nat) (x : Term 1) :
    Pattern.eval (oneArg X) (tagTerm j x) = Coding.node j (Pattern.eval (oneArg X) x) := by
  rw [tagTerm,binaryEval,numeralEval,eval_nodeCode]

theorem joinEval (j : Nat) (x y : Term 1) :
    Pattern.eval (oneArg X) (joinCode j x y) =
      Coding.node j (Coding.pair (Pattern.eval (oneArg X) x) (Pattern.eval (oneArg X) y)) := by
  rw [joinCode,tagEval,binaryEval,eval_pairCode]

theorem interpreted (c : Cost d) (t : Aux.Num) {u j a : Nat}
    (hu : Pattern.eval ρ m = Coding.pair u j) (hi : Pattern.eval ρ i = a)
    (hx : Pattern.eval ρ x = t.code) (fit : Aux.width t ≤ (Agree.Leaf.saved u j).length + (a+1))
    (X : Nat) :
    Works ρ (Agree.Paired.result c.large m i x) X (int true u j a X t) (int false u j a X t) := by
  induction t generalizing x with
  | var b =>
    refine changeInput (f := Agree.Paired.machine c.large) (y := cons .zero (.numeral b)) ?_ ?_
    · rw [consEval,numeralEval,hx]; rfl
    · refine via (variableAt c.large m i (.numeral b)) ?_
      exact variableWorks c (m := .var 0) (i := .var 1) (x := .var 2)
        hu hi (numeralEval ρ b) fit X
  | zero =>
    refine changeInput (f := Agree.Paired.machine c.large) (y := cons .one .zero) ?_ ?_
    · rw [consEval,hx]; rfl
    · refine via (literal c.large m i .zero) ?_
      simp only [int,integerAt,Specialize.term,tagEval]
      exact blankAt c X
  | succ v ih =>
    refine changeInput (f := Agree.Paired.machine c.large) (y := cons (.numeral 2) (.numeral v.code)) ?_ ?_
    · rw [consEval,numeralEval,numeralEval,hx]; rfl
    · refine via (successor c.large m i (.numeral v.code)) ?_
      simp only [int,integerAt,Specialize.term,tagEval]
      exact inc c (p := .var 4) (carry rfl (ih (numeralEval _ _) fit))
  | add v w ih it =>
    refine changeInput (f := Agree.Paired.machine c.large)
      (y := cons (.numeral 3) (Travel.pair (.numeral v.code) (.numeral w.code))) ?_ ?_
    · rw [consEval,numeralEval,Travel.pair,binaryEval,numeralEval,numeralEval,eval_pairCode,hx]; rfl
    · refine via (plus c.large m i (.numeral v.code) (.numeral w.code)) ?_
      simp only [int,integerAt,Specialize.term,joinEval]
      exact combine c false (p := .var 4) (q := .var 5)
        (carry rfl (ih (numeralEval _ _) (Nat.max_le.mp fit).1))
        (carry rfl (it (numeralEval _ _) (Nat.max_le.mp fit).2))
  | mul v w ih it =>
    refine changeInput (f := Agree.Paired.machine c.large)
      (y := cons (.numeral 4) (Travel.pair (.numeral v.code) (.numeral w.code))) ?_ ?_
    · rw [consEval,numeralEval,Travel.pair,binaryEval,numeralEval,numeralEval,eval_pairCode,hx]; rfl
    · refine via (times c.large m i (.numeral v.code) (.numeral w.code)) ?_
      simp only [int,integerAt,Specialize.term,joinEval]
      exact combine c true (p := .var 4) (q := .var 5)
        (carry rfl (ih (numeralEval _ _) (Nat.max_le.mp fit).1))
        (carry rfl (it (numeralEval _ _) (Nat.max_le.mp fit).2))
end AuxFold.Numeric
end Step
end Fabric
end NumberSite

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded


