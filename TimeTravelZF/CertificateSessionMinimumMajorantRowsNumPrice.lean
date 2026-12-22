import TimeTravelZF.CertificateSessionMinimumMajorantRowsNat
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
set_option maxHeartbeats 4200000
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


theorem numberPrice {u : Aux.F → Aux.Num} (h : NumLift.Size u) :
    Priced (fun A => num (u A)) := by
  have z : NegLift.Syntax (fun A => .row (u A) 0) :=
    (.constant 5 : Below (fun _ => 5)).join
      ((h.join (.constant 0)).congr (fun _ => Nat.le_succ _))
  exact (unpackProgram (a := fun A => num (u A)) (b := fun _ => lit 0) (j := 5) (codePrice z)).1

theorem literalPrice {i : Aux.F → Nat} (h : Below i) : Priced (fun A => lit (i A)) :=
  SignatureCost.price (j := 0) (numberPrice (u := fun A => .var (i A)) ((Below.constant 0).join h))

theorem indexBound {i : Aux.F → Nat} (h : Small (fun A => Term.numeral (n := n) (i A))) : Below i := by
  have le (j : Nat) : j ≤ term (Term.numeral (n := n) j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      change j+1 ≤ Coding.node 1 (Coding.node 1 (Coding.node (Arithmetic.Certificate.program .succ)
        (Coding.node (term (Term.numeral (n := n) j)) 0)))
      exact Nat.lt_of_le_of_lt ih (Nat.lt_trans left (Nat.lt_trans Arithmetic.Certificate.Majorant.right (Nat.lt_trans Arithmetic.Certificate.Majorant.right Arithmetic.Certificate.Majorant.right)))
  exact h.congr (fun A => le _)

theorem eqOfDer {x y : Aux.F → Term n} (h : Der (fun A => .eq (x A) (y A))) :
    Equal x y := by
  refine ⟨?_,?_,h⟩ <;> obtain ⟨p,hp⟩ := h <;>
    have z : Below (fun A => Coding.node 1 (Coding.node (term (x A)) (term (y A)))) :=
      (Below.rawHead (p := p) hp).second
  · exact z.second.first
  · exact z.second.second

theorem unaryEqual (f : Program 1) {x y : Aux.F → Term n} (h : Equal x y) :
    Equal (fun A => .unary f (x A)) (fun A => .unary f (y A)) := by
  let u (A : Aux.F) : Fin 1 → Term n := Fin.cases (x A) Fin.elim0
  let v (A : Aux.F) : Fin 1 → Term n := Fin.cases (y A) Fin.elim0
  exact Equal.replace (u := u) (v := v) (f := fun _ => f) (.constant _) (.refl (un f h.src))
    (Fin.cases h (fun i => Fin.elim0 i))

theorem literalReads {i : Aux.F → Nat} (h : Below i) :
    Reads (Library.Encode.args (n := n)) (fun A => lit (i A)) (fun A => .numeral (i A)) := by
  refine ⟨literalPrice h,eqOfDer ?_⟩
  let X (j : Nat) (_ : Unit) := Formula.eq (val (n := n) (lit j)) (.numeral j)
  refine natDer (fun _ => 0) X ?_ ?_ (v := fun _ => ()) h (.constant _)
  · intro _ _
    exact (Equal.fixed (Library.Encode.zero (n := n))).cert
  · intro j v hj _ ih
    let fs (A : Aux.F) := Arguments.cons (lit (j A)) .nil
    have c := Equal.comp (f := fun _ => Program.succ) (fs := fs) (Library.Encode.args (n := n))
      (.constant _) ((literalPrice hj).join (.constant 0))
    have y := eqOfDer (x := fun A => val (n := n) (lit (j A))) (y := fun A => .numeral (j A)) ih
    exact (Equal.replace (f := fun _ => Program.succ)
      (v := fun A => (Fin.cases (Term.numeral (n := n) (j A)) Fin.elim0 : Fin 1 → Term n))
      (.constant _) c (Fin.cases y (fun i => Fin.elim0 i))).cert

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
