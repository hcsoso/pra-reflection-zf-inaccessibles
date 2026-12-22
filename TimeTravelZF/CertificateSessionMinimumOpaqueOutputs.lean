import TimeTravelZF.CertificateSessionMinimumOpaqueCodes
import TimeTravelZF.CertificateSessionMinimumOpaqueLiteral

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
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (skipped)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Mode.Screen
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Routing (emitSelected updateSelected)
namespace MinimumBody
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection

open CommandProof (advances)
open Arithmetic.Certificate
open History.Generate (triple)


namespace Opaque

set_option maxRecDepth 9000
open MinimumFold
open Slot (compiled)
open Scan (cons)
open ScannerCode (fixedP)


open Aux Aux.Replay.Numeric Stopping
open AddressCode (ctxCode)
open Pattern (eval)
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger

def chain (D : Session) : Ctx → Tail
  | [] => zero
  | A :: Γ => prepend (source D A) (chain D Γ)

namespace Codes
def Exact (C : Codes) (D : Session) :=
  (∀ A, eval (Descend.single (formulaCode A)) C.gate = program (Minimum.Gate.code A)) ∧
  ∀ p Γ,
    Search.compiles C.check (fun A => (source D A).check) p Γ ∧
    Search.compiles C.physical (fun A => (source D A).physical) p Γ ∧
    Search.compiles C.next (fun A => (source D A).next) p Γ ∧
    Search.compiles C.resume (fun A => (source D A).resume) p Γ

def lift (u : Term 1) : Program 2 := (Test.term u).apply₁ (.proj 0)
theorem complete (D : Session)
    (hc : GateCode.Generates (fun A => (source D A).check))
    (hp : GateCode.Generates (fun A => (source D A).physical))
    (hn : GateCode.Generates (fun A => (source D A).next))
    (hr : GateCode.Generates (fun A => (source D A).resume)) :
    ∃ C : Codes, C.Exact D := by
  obtain ⟨u,h⟩ := GateCode.singleGate
  obtain ⟨c,f⟩ := hc
  obtain ⟨q,g⟩ := hp
  obtain ⟨j,k⟩ := hn
  obtain ⟨r,l⟩ := hr
  exact ⟨⟨u,lift c,lift q,lift j,lift r⟩,h,fun _ _ =>
    ⟨fun A _ => f A,fun A _ => g A,fun A _ => k A,fun A _ => l A⟩⟩

theorem chainEq (D : Session) (Γ : Ctx) :
    chain D Γ = ⟨GateCode.chain Γ,
      Search.choose (fun A => (source D A).check) (fun A => (source D A).next) (.zero 3) Γ,
      Search.choose (fun A => (source D A).physical) (fun A => (source D A).resume) (.zero 3) Γ⟩ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => rw [chain,ih]; rfl

theorem output {C : Codes} (h : C.Exact D) (p : Nat) (Γ : Ctx) :
    C.gateSearch.machine.eval (two (ctxCode Γ) p) = program (chain D Γ).gate ∧
    C.nextSearch.machine.eval (two (ctxCode Γ) p) = program (chain D Γ).next ∧
    C.resumeSearch.machine.eval (two (ctxCode Γ) p) = program (chain D Γ).resume := by
  rw [chainEq]
  obtain ⟨a,b,c,d⟩ := h.2 p Γ
  exact ⟨Search.legacyEq h.1 Γ p,(Search.mk (.zero 3) C.check C.next).guardedEq a c,
    (Search.mk (.zero 3) C.physical C.resume).guardedEq b d⟩

theorem packedEq {ρ : Fin n → Nat} {x : Term n} {f : Program 3}
    (e : eval ρ x = program f) : eval ρ (packedCode x) = program (Legacy.binary f) :=
  GateCode.threeArgsEq e (Pattern.numeralEval _ _) (Pattern.numeralEval _ _) (Pattern.numeralEval _ _)

end Codes
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
