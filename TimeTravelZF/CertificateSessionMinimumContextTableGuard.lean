import TimeTravelZF.CertificateSessionMinimumContextTableSpec

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open Program PRLogic PRA Parameter Coding
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session
open Dynamic.Session.PhysicalLaunch.FirstIssues.LeastStep
open Admission.Verify.Ticket
open AddressCode (ctxCode)
open Aux.Replay.Numeric.Internal.TreeScan.Travel (cat)
open Inaccessible.Induction.Transfer (Index.bodies)

set_option maxHeartbeats 260000
set_option pp.maxSteps 85
set_option maxRecDepth 8000


open Admission.Verify (gateAt)
open PhysicalLaunch.FirstIssues.LeastStep.SiteCredit (rawCode)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open Aux.Replay.Numeric.Internal


open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open PathFold.Packed
open ContextCode (shrink)
open ContextCode.Vary (inputs)
open Scan (slots)
namespace Table

variable (b : Setup) (L : Aux.Ctx) (U : Slot 3)

def inner := (source b L).subst inputs

theorem innerEq : inner b L = lookup b.C.gate (catalogue (.var 1) L)
    ((lift (fuel b.k)).subst inputs) := by
  rw [inner,source,Search.symbol,Term.subst_binary,cat,Term.subst_binary,numberSubst]
  rfl

def guarded (f : Nat → Term 2) : Slot 2 :=
  ⟨b.width,f,fun i => ((spec b L U).unarySymbols i).subst inputs⟩

theorem wiring (f : Nat → Term 2) : b.Wiring (guarded b L U f) (shrink 0) (shrink 1)
    (lookup b.C.gate (catalogue (.var 1) L) ((lift (fuel b.k)).subst inputs)) := by
  rw [← innerEq]
  let S := guarded b L U f
  have gt : 3 < S.arity := Nat.lt_trans (by decide : 3 < 7)
    (required b.k b.C b.ports b.z (fun _ => .zero) .zero b.space).wide
  have h2 : 2 < S.arity := Nat.lt_trans (by decide) gt
  have h0 : 0 < S.arity := Nat.lt_trans (by decide) gt
  constructor
  · refine (Slot.markCode S (.zero S.arity)).trans (congrArg RootCode.gate ?_)
    change (Term.binary (Fuel.price b.k) (.var 0) (.var 1)).subst inputs = _
    rw [Term.subst_binary]
    rfl
  · exact (Slot.markCode S (.proj ⟨2,h2⟩)).trans
      (congrArg RootCode.gate (wrapEq b.k inputs (source b L)))
  · exact (Slot.markCode S (.proj ⟨0,h0⟩)).trans
      (congrArg RootCode.gate (admitEq b.k inputs (source b L)))
  · rfl

end Table
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
