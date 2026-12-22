import TimeTravelZF.CertificateSessionMinimumOpaqueSemanticLiteral
import TimeTravelZF.CertificateSessionMinimumFuelGen
import TimeTravelZF.CertificateSessionMinimumSeeded
import TimeTravelZF.CertificateSessionMinimumRebuildCodePrograms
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


namespace Codes

structure AtPrice (C : Codes) (D : Session) (v : Nat) (f : Program 1) : Prop where
  gate : ∀ A, eval (Descend.single (formulaCode A)) C.gate = program (Minimum.Gate.code A)
  check : ∀ Γ, Search.compiles C.check (fun A => (source D A).check) v Γ
  physical : ∀ Γ, Search.compiles C.physical (fun A => (source D A).physical) v Γ
  next : ∀ Γ, Search.compiles C.next (fun A => (source {D with fuel := f} A).next) v Γ
  resume : ∀ Γ, Search.compiles C.resume (fun A => (source D A).resume) v Γ

def Fueled (C : Codes) (D : Session) := ∀ f : Program 1, C.AtPrice D (program f) f

theorem generators (D : Session) : ∃ C : Codes, C.Fueled D := by
  obtain ⟨u,h⟩ := GateCode.singleGate
  obtain ⟨c,hc⟩ := checkGen D
  obtain ⟨p,hp⟩ := physicalGen D
  obtain ⟨t,ht⟩ := fuelGen D
  obtain ⟨r,hr⟩ := resumeGen D
  exact ⟨⟨u,lift c,lift p,t,lift r⟩,fun f =>
    ⟨h,fun _ A _ => hc A,fun _ A _ => hp A,fun _ A _ => ht A f,fun _ A _ => hr A⟩⟩

variable {C : Codes} {m v : Nat} {f : Program 1}

theorem pullAt {b : Nat} {u : Program 2} {q : Aux.F → Program 3}
    (e : (seed m).eval (Descend.single v) = b)
    (h : ∀ Γ, Search.compiles u q b Γ) :
    ∀ Γ, Search.compiles (Search.pull (seed m) u) q v Γ := by
  intro Γ A a
  rw [Search.pull,app₂,project,first₂,app₁,project,last₂]
  exact (congrArg (fun x => u.eval (two (formulaCode A) x)) e).trans (h Γ A a)

theorem seededAt (h : C.Fueled D) (e : (seed m).eval (Descend.single v) = program f) :
    (C.seeded m).AtPrice D v f :=
  ⟨(h f).gate,pullAt e (h f).check,pullAt e (h f).physical,
    pullAt e (h f).next,pullAt e (h f).resume⟩

end Codes
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
