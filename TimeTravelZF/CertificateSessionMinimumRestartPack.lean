import TimeTravelZF.CertificateSessionMinimumPackSemantic
import TimeTravelZF.CertificateSessionMinimumRestartUniform
import TimeTravelZF.CertificateSessionMinimumFuelSemantic
import TimeTravelZF.CertificateSessionMinimumRunPack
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



namespace Restart
open Render (Context)
open Uniform.Fields.Searches (chosen)
open Candidate.Bounded (search)

variable {d m : Nat} {C : Codes} {ρ : Fin 2 → Nat} {Γ : Ctx}
variable (a table t : Term m) (L : HistoryInduction.Language)
variable (B : Program 2) (F : Pack.Data m) (raw : Term 2)

def plan (d : Nat) (D : Session) (a table t : Term m) (C : Codes) (L : HistoryInduction.Language) :=
  Context.program d D a table t (C.seeded m) L

theorem packedRender (ok : Ready D m d) (marker : D.fuel = Slot.unaryMark (.zero d))
    (h : C.Fueled D) (A : Aux.F) (fits : Context.PriceRoom d D A) (ρ : Fin 2 → Nat) :
    let v := eval ρ (Pack.param D.k C F raw)
    eval (two (formulaCode A) v) (rendered d D a table t A) =
      eval (two (formulaCode A) v) ((plan d D a table t C L).witness (.var 0) param) := by
  obtain ⟨f,e⟩ := Pack.priceValid D.k ρ
  refine Context.priced h fits ok.seed.wide a table t L
    ((Pack.seedEval D.k C F raw ρ).trans e) ?_
  rw [marker]
  exact (Pack.priceEval D.k C F raw ρ d (formulaCode A)).trans e

theorem packedUniform (ok : Ready D m d) (marker : D.fuel = Slot.unaryMark (.zero d))
    (h : C.Fueled D) (fits : ∀ A ∈ Γ, Context.PriceRoom d D A)
    (bound : ∀ A ∈ Γ, Bound (plan d D a table t C L) ok a table t B A
      (eval ρ (Pack.param D.k C F raw))) :
    let P := plan d D a table t C L
    (Filter.allowed Candidate.base (Candidate.check P (search P B))).eval
      (two (ctxCode Γ) (eval ρ (Pack.param D.k C F raw))) = 1 :=
  uniform _ rfl rfl ok a table t B Γ _
    (fun A mem => packedRender a table t L F raw ok marker h A (fits A mem) ρ) bound

theorem chosenEq (ok : Ready D m d) (marker : D.fuel = Slot.unaryMark (.zero d))
    (h : C.Fueled D) (hx : eval ρ raw = ctxCode Γ)
    (fits : ∀ A ∈ Γ, Context.PriceRoom d D A)
    (bound : ∀ A ∈ Γ, Bound (plan d D a table t C L) ok a table t B A
      (eval ρ (Pack.param D.k C F raw))) :
    eval ρ (chosen d D a table t C L (search (plan d D a table t C L) B) D.k F raw) =
      ctxCode Γ := by
  let P := plan d D a table t C L
  let check := Candidate.check P (search P B)
  have yes : eval ρ (Candidate.flag check (Pack.program D.k C F) raw Pack.input) = 1 := by
    rw [Candidate.flag,TupleCode.binaryEval,hx]
    exact packedUniform a table t L B F raw ok marker h fits bound
  exact (RootCode.guarded ρ raw .zero yes).trans hx

end Restart
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
