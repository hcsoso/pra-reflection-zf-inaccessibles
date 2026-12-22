import TimeTravelZF.CertificateSessionMinimumOpaque
import TimeTravelZF.CertificateSessionMinimumGuards
import TimeTravelZF.CertificateAdmissionAgreement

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

structure Codes where
  gate : Term 1
  check : Program 2
  physical : Program 2
  next : Program 2
  resume : Program 2

namespace Codes

def gateSearch (C : Codes) := (Search.legacy C.gate).guarded
def nextSearch (C : Codes) := (Search.mk (.zero 3) C.check C.next).guarded
def resumeSearch (C : Codes) := (Search.mk (.zero 3) C.physical C.resume).guarded

variable (C : Codes) (S : Slot 2) (Ξ : List (Formula 2))

structure AtHead (x p : Term 2) (e : Head) where
  gate : compiled S Ξ (.binary C.gateSearch.test x p) e.gate
  check : compiled S Ξ (.binary C.nextSearch.test x p) e.check
  physical : compiled S Ξ (.binary C.resumeSearch.test x p) e.physical
  next : compiled S Ξ (.binary C.nextSearch.take x p) e.next
  resume : compiled S Ξ (.binary C.resumeSearch.take x p) e.resume

structure AtTail (xs p : Term 2) (s : Tail) where
  gate : compiled S Ξ (C.gateSearch.symbol xs p) s.gate
  next : compiled S Ξ (C.nextSearch.symbol xs p) s.next
  resume : compiled S Ξ (C.resumeSearch.symbol xs p) s.resume

variable {C S Ξ} {x xs p : Term 2} {e : Head} {s : Tail}

def base (gt : 3 < S.arity) (lt : Slot.peak GateCode.fallback < S.arity) :
    C.AtTail S Ξ .zero p zero where
  gate := (C.gateSearch.nilEq p).eqTrans (compiled.fixed GateCode.fallback lt)
  next := (C.nextSearch.nilEq p).eqTrans (compiled.fixed (.zero 3) (by change 0 < S.arity; omega))
  resume := (C.resumeSearch.nilEq p).eqTrans (compiled.fixed (.zero 3) (by change 0 < S.arity; omega))

def extend (gt : 3 < S.arity) (h : C.AtHead S Ξ x p e) (t : C.AtTail S Ξ xs p s) :
    C.AtTail S Ξ (cons x xs) p (prepend e s) where
  gate := by
    have one : compiled S Ξ (.binary C.gateSearch.take x p) (constNat 1 1) :=
      (Search.legacyTake C.gate x p).eqTrans (compiled.fixed (constNat 1 1)
        (Nat.lt_of_lt_of_le (by decide : Slot.peak (constNat 1 1) < 4) gt))
    exact (C.gateSearch.consEq x xs p).eqTrans (Admission.Verify.chooseCode gt h.gate one t.gate)
  next := (C.nextSearch.consEq x xs p).eqTrans (compiled.selectThree gt h.check h.next t.next)
  resume := (C.resumeSearch.consEq x xs p).eqTrans
    (compiled.selectThree gt h.physical h.resume t.resume)

def packedCode (f : Term n) :=
  GateCode.threeArgs f (fixedP (.proj (n := 2) 0)) (fixedP (.proj (n := 2) 1)) (fixedP (.zero 2))

def packedAgreement (gt : 3 < S.arity) {v : Program 3} {f : Term 2} (ok : compiled S Ξ f v) :
    compiled S Ξ (packedCode f) (Legacy.binary v) :=
  compiled.three gt ok (compiled.fixed (.proj (n := 2) 0) (by change 0 < S.arity; omega))
    (compiled.fixed (.proj (n := 2) 1) (by change 0 < S.arity; omega))
    (compiled.fixed (.zero 2) (by change 0 < S.arity; omega))

end Codes
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
