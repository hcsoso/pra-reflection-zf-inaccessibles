import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationRuntime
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
open Pattern (eval numeralEval)
variable {A B : DynamicSite} {X a b c e : Nat}
def ρ : Fin 0 → Nat := Fin.elim0
def lit (p : Program 3) : Term 0 := .numeral (program p)
def pin (d : Nat) (A B : DynamicSite) :=
  Six.slot d (lit A.principal) (lit A.subject) (lit A.proof)
    (lit B.principal) (lit B.subject) (lit B.proof)

def yields (s : DynamicSite) (X a b : Nat) :=
  s.principal.eval (argsAt X) = a ∧ s.subject.eval (argsAt X) = b

theorem capture {p : Program 3} (h : Runs ρ ((pin d A B).code p) (argsAt X) a) :
    (Six.specialize d p A.principal A.subject A.proof B.principal B.subject B.proof).eval
      (argsAt X) = a := by
  obtain ⟨q,v,z⟩ := h
  have w := Six.eval (d := d) (ρ := ρ) (A := A.principal) (B := A.subject) (C := A.proof)
    (E := B.principal) (F := B.subject) (G := B.proof)
    (numeralEval _ _) (numeralEval _ _) (numeralEval _ _) (numeralEval _ _)
    (numeralEval _ _) (numeralEval _ _) p
  rw [programUnique _ q (w.symm.trans v)]
  exact z

theorem scalarEval (t : Term 1) (X : Nat) :
    (scalar t).eval (argsAt X) = Pattern.eval (oneArg X) t := rfl

theorem token {p : Program 3} {x : Term 0} (e : x = lit p)
    (h : p.eval (argsAt X) = a) : Runs ρ x (argsAt X) a := by
  subst x
  exact ⟨p,numeralEval _ _,h⟩

variable (lt : 4 < d)
theorem threeLt (lt : 4 < d) : 3 < d := Nat.lt_trans (by decide : 3 < 4) lt

theorem first (B : DynamicSite) (h : yields A X a b) :
    Computes (pin d A B) ρ (oneArg X) ((model (threeLt lt)).headAt (.var 0)) a ∧
    Computes (pin d A B) ρ (oneArg X) ((model (threeLt lt)).body (.var 0)) b := by
  let S := pin d A B
  exact ⟨Computes.call (S := S) lt X a (token S.replaceMarker h.1),
    Computes.call (S := S) lt X b
      (token (S.replaceAuxiliary ⟨0,Nat.lt_trans (by decide : 0 < 3) (threeLt lt)⟩) h.2)⟩

theorem other (A : DynamicSite) (h : yields B X a b) :
    Computes (pin d A B) ρ (oneArg X) ((second lt).headAt (.var 0)) a ∧
    Computes (pin d A B) ρ (oneArg X) ((second lt).body (.var 0)) b := by
  let S := pin d A B
  exact ⟨Computes.call (S := S) lt X a
      (token (S.replaceAuxiliary ⟨2,Nat.lt_trans (by decide : 2 < 3) (threeLt lt)⟩) h.1),
    Computes.call (S := S) lt X b (token (S.replaceAuxiliary ⟨3,threeLt lt⟩) h.2)⟩

include lt
theorem unary (j : Nat) (h : yields A X a b) :
    yields (render d (single j (model (threeLt lt))) A A) X (Coding.node j a) (Coding.node j b) := by
  have v := first lt A h
  have l := Nat.lt_trans (by decide : 1 < 4) lt
  exact ⟨capture (Computes.scalarAt l (argsAt X) (Computes.tag j lt v.1)),
    capture (Computes.scalarAt l (argsAt X) (Computes.tag j lt v.2))⟩

theorem join (h : yields A X a b) (u : yields B X c e) :
    yields (render d (both (model (threeLt lt)) (second lt)) A B) X
      (Coding.node 9 (Coding.pair a c)) (Coding.node 9 (Coding.pair b e)) := by
  have v := first lt B h
  have w := other lt A u
  have l := Nat.lt_trans (by decide : 1 < 4) lt
  exact ⟨capture (Computes.scalarAt l (argsAt X) (Computes.join 9 lt v.1 w.1)),
    capture (Computes.scalarAt l (argsAt X) (Computes.join 9 lt v.2 w.2))⟩

end AuxFold.Runtime
end Step
end Fabric
end NumberSite

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded


