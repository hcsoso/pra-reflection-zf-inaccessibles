import TimeTravelZF.CertificateSessionMinimumMajorantRowsNumOps
import TimeTravelZF.CertificateSessionMinimumMajorantRowsUnderSlots
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 250000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

namespace AgreementCost

open TreeScan.Library TreeScan.Library.Partial
open Source.Quote (form num lit mk)
open Library.Encode (val)
open Arithmetic.Certificate.Majorant (left right)
open Arithmetic.Certificate (term)
attribute [local irreducible] Arithmetic.Certificate.term

open Script.Scan Lowering


namespace Under
variable {i d : Aux.F → Nat} {v z : Aux.F → Term n}


variable {l r : Aux.F → E n}

def Fills (d : Aux.F → Nat) (v : Aux.F → Term n) (l : Aux.F → E n) :=
  Equal (fun A => .binary fillCode (Partial.encode (l A)) (Partial.request (d A) (v A)))
    (fun A => Partial.encode (Partial.fill (d A) (v A) (l A)))

theorem Fills.source (h : Fills d v l) : Small (fun A => Partial.encode (l A)) :=
  headSmall (x := fun A => Partial.encode (l A)) (y := fun A => Partial.request (d A) (v A))
    fillCode h.src

theorem literalShape (t : E n) (e : labelOf t = 0) : t = E.lit (payloadOf t) := by
  cases t <;> first | rfl | simp [labelOf,Partial.key] at e
  split at e <;> contradiction

theorem nonlitInc (t : E n) (e : labelOf t ≠ 0) : inc t = E.next t := by
  cases t <;> first | rfl | exact False.elim (e rfl)

theorem nonlitCombine (m : Bool) (t u : E n) (e : ¬(labelOf t = 0 ∧ labelOf u = 0)) :
    Partial.combine m t u = E.bin m t u := by
  cases t <;> cases u <;> first | rfl | exact False.elim (e ⟨rfl,rfl⟩)

theorem single (hd : Below d) (hv : Small v) (h : Fills d v l) :
    Fills d v (fun A => inc (l A)) := by
  apply eqOfDer
  apply branches (fun A => labelOf (l A) = 0)
  · intro s hs zero
    have b := payloadSmall (t := fun A => l (s A)) (pull h.source hs) zero
    have q := keepBound (un .succ b) (bin .pairCode (numeralSmall (pull hd hs))
      (y := fun A => v (s A)) (pull hv hs))
    have eq (A : Aux.F) : inc (l (s A)) = E.lit (.unary .succ (payloadOf (l (s A)))) :=
      congrArg inc (literalShape _ (zero A))
    simp only [eq]
    exact q
  · intro s hs nz
    have a := succBound keepValue replaceIndex
      (a := fun A => Partial.encode (l A)) (w := fun A => Partial.request (d A) (v A))
      (t := fun A => Partial.fill (d A) (v A) (l A)) h.source
      (bin .pairCode (numeralSmall hd) hv) h
    simp only [nonlitInc _ (nz _)]
    exact (restrictEq a hs).cert


theorem double (m : Bool) (hd : Below d) (hv : Small v) (h : Fills d v l) (g : Fills d v r) :
    Fills d v (fun A => Partial.combine m (l A) (r A)) := by
  apply eqOfDer
  apply branches (fun A => labelOf (l A) = 0 ∧ labelOf (r A) = 0)
  · intro s hs zero
    have a := payloadSmall (t := fun A => l (s A)) (pull h.source hs) (j := 0) (fun A => (zero A).1)
    have b := payloadSmall (t := fun A => r (s A)) (pull g.source hs) (j := 0) (fun A => (zero A).2)
    have q := keepBound (bin (Partial.op m) a b) (bin .pairCode (numeralSmall (pull hd hs))
      (y := fun A => v (s A)) (pull hv hs))
    have eq (A : Aux.F) : Partial.combine m (l (s A)) (r (s A)) =
        E.lit (.binary (Partial.op m) (payloadOf (l (s A))) (payloadOf (r (s A)))) :=
      (congrArg (fun p => Partial.combine m p (r (s A))) (literalShape _ (zero A).1)).trans
        (congrArg (Partial.combine m (.lit (payloadOf (l (s A))))) (literalShape _ (zero A).2))
    simp only [eq]
    exact q
  · intro s hs nz
    have a := binBound keepValue replaceIndex m
      (a := fun A => Partial.encode (l A)) (b := fun A => Partial.encode (r A))
      (w := fun A => Partial.request (d A) (v A))
      (t := fun A => Partial.fill (d A) (v A) (l A))
      (u := fun A => Partial.fill (d A) (v A) (r A)) h.source g.source
      (bin .pairCode (numeralSmall hd) hv) h g
    simp only [nonlitCombine m _ _ (nz _)]
    exact (restrictEq a hs).cert

end Under

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
