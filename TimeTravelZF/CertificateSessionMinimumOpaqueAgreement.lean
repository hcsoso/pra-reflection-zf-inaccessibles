import TimeTravelZF.CertificateSessionMinimumOpaqueRename
import TimeTravelZF.CertificateSessionMinimumOpaqueTemplates
import TimeTravelZF.CertificateSessionMinimumFrameTransfer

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



namespace Context
variable (r s : Context m)

structure Agreement : Prop where
  waiting : r.S.form r.σ (r.D.waitingState r.a r.table r.t) =
    s.S.form s.σ (s.D.waitingState s.a s.table s.t)
  mode : r.S.form r.σ (modeAt 2 r.t) = s.S.form s.σ (modeAt 2 s.t)
  fallback : r.S.expr (r.σ 0) (.unary GateCode.fallback (Frozen.callAddress r.t)) =
    s.S.expr (s.σ 0) (.unary GateCode.fallback (Frozen.callAddress s.t))
  trueCode : r.S.expr (r.σ 0) .one = s.S.expr (s.σ 0) .one
  called : ∀ u, r.call u = s.call u
  tested : ∀ u, app r.S r.σ u (triple r.a r.t .zero) 0 = app s.S s.σ u (triple s.a s.t .zero) 0
  physical : ∀ u, r.word u 0 = s.word u 0
  advanced : ∀ u, r.advanced u = s.advanced u
  observed : ∀ u, r.observed u = s.observed u

namespace Agreement
variable {r s} (h : Agreement r s)
include h

theorem onClaim (C : Codes) (xs p : Term 2) :
    r.claimCode C xs p = s.claimCode C xs p := by
  simp only [claimCode,h.waiting,h.mode,h.fallback,h.called,h.advanced,h.observed]

theorem onWitness (C : Codes) (x p : Term 2) :
    r.witnessCode C x p = s.witnessCode C x p := by
  simp only [witnessCode,h.waiting,h.mode,h.trueCode,h.called,h.tested,h.physical,h.advanced,h.observed]

end Agreement

variable (C : Codes) (A : AmbientData m) (L : HistoryInduction.Language)

def scheme : Scheme :=
  ⟨L,A.width,A.context,.zero 2,r.claimProgram C,r.witnessProgram C,.zero 1,.zero 2,.zero 3⟩

def frame {p : Term 2} (gt : 3 < s.S.arity) (ok : s.S.Good Ξ)
    (env : s.σ = A.slots p)
    (agree : ∀ x, Agreement s (r.rename (Scan.slots x p))) :
    Frame C (r.scheme C A L) Ξ p m where
  slot := s.S
  D := s.D
  a := s.a
  table := s.table
  t := s.t
  σ := s.σ
  wide := gt
  valid := ok
  env := by rw [env]; exact A.env p
  G := A.scope p
  ctx := A.scopeEq p
  claimEq := by
    intro xs tail h
    have read := r.readClaim (Ξ := Ξ) C xs p
    rw [← (agree xs).onClaim] at read
    exact (s.claimEq C gt h).eqTrans read.symmEq

def entryEq {p x : Term 2} {e : Head} (gt : 3 < s.S.arity) (ok : C.AtHead s.S Ξ x p e)
    (agree : Agreement s (r.rename (Scan.slots x p))) :
    Proof Ξ (.eq (s.S.form s.σ (witness s.D s.a s.table s.t e))
      ((r.scheme C A L).witness x p)) := by
  have read := r.readWitness (Ξ := Ξ) C x p
  rw [← agree.onWitness] at read
  exact (s.witnessEq C gt ok).eqTrans read.symmEq

end Context
end Render
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
