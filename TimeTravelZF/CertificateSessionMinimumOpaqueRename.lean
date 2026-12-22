import TimeTravelZF.CertificateSessionMinimumOpaqueRender
import TimeTravelZF.CertificatePackedRename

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


open Assembly Scan
open Pattern (Slots)
open History.Generate.Command

namespace Render
variable {m j : Nat} {S : Slot 2} {Ξ : List (Formula 2)} {σ : Slots 2 m}


open Pattern (replace substCons substNum substArgs)
open PathFold.Packed.Rename (subExpr subForm)
variable (ρ : Fin 2 → Term 2)

theorem substApp (S : Slot 2) (σ : Slots 2 m) (code : Term 2) (xs : Fin j → Term m) (d : Nat) :
    (app S σ code xs d).subst ρ =
      app (PathFold.Packed.Rename.slot ρ S) (replace ρ σ) (code.subst ρ) xs d := by
  simp only [app,appCode,substCons,Term.subst_one,substNum,Slot.tuple,substArgs,subExpr]
  rfl

theorem substPlug (σ : Slots 2 m) (v : Nat → Term 2) :
    replace ρ (plug σ v) = plug (replace ρ σ) (fun d => (v d).subst ρ) := by
  funext d i
  cases i using Fin.cases <;> rfl

namespace Context

def rename (r : Context m) (ρ : Fin 2 → Term 2) : Context m :=
  { r with S := PathFold.Packed.Rename.slot ρ r.S, σ := replace ρ r.σ }

variable (r : Context m) (C : Codes)

theorem substObserved (u : Term 2) :
    (r.observed u).subst ρ = (r.rename ρ).observed (u.subst ρ) := by
  simp only [observed,word,subForm,substPlug,substApp]
  rfl

theorem substAdvanced (u : Term 2) :
    (r.advanced u).subst ρ = (r.rename ρ).advanced (u.subst ρ) := by
  simp only [advanced,subForm,substPlug,substApp,Codes.packedCode,GateCode.threeArgs,
    GateCode.app,fixedP,substCons,substNum]
  rfl

theorem substClaim (x p : Term 2) : (r.claimCode C x p).subst ρ =
    (r.rename ρ).claimCode C (x.subst ρ) (p.subst ρ) := by
  simp only [claimCode,arrow,Assembly.neg,Assembly.bottom,equals,call,substCons,substNum,
    Term.subst_zero,Term.subst_one,subForm,substObserved,substAdvanced,substApp,subExpr,
    Search.symbol,Term.subst_binary]
  rfl

theorem substWitness (x p : Term 2) : (r.witnessCode C x p).subst ρ =
    (r.rename ρ).witnessCode C (x.subst ρ) (p.subst ρ) := by
  simp only [witnessCode,arrow,Assembly.conj,equals,call,word,substCons,substNum,
    Term.subst_one,subForm,substObserved,substAdvanced,substApp,subExpr,Term.subst_binary]
  rfl

def claimProgram := Inputs.Test.term (r.claimCode C (.var 0) (.var 1))
def witnessProgram := Inputs.Test.term (r.witnessCode C (.var 0) (.var 1))

def readClaim (x p : Term 2) :
    Proof Ξ (.eq (.binary (r.claimProgram C) x p) ((r.rename (Scan.slots x p)).claimCode C x p)) := by
  have h := Inputs.Test.termEq (Δ := Ξ) (Scan.slots x p) (r.claimCode C (.var 0) (.var 1))
  rw [substClaim] at h
  exact h

def readWitness (x p : Term 2) :
    Proof Ξ (.eq (.binary (r.witnessProgram C) x p) ((r.rename (Scan.slots x p)).witnessCode C x p)) := by
  have h := Inputs.Test.termEq (Δ := Ξ) (Scan.slots x p) (r.witnessCode C (.var 0) (.var 1))
  rw [substWitness] at h
  exact h

end Context
end Render
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
