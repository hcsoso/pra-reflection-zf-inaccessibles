import TimeTravelZF.CertificateSessionMinimumMajorantRowsNumOps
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
attribute [local irreducible] Arithmetic.Certificate.term

open Script.Scan Lowering

def highZero (w : Term n) :=
  Formula.eq (.binary Partial.closeCode (tagTerm 1 .zero) w) (tagTerm 0 .zero)

def highZeroProof (w : Term n) : Proof [] (highZero w) := by
  let ys : Fin 2 → Term n := Fin.cases .zero (Fin.cases w Fin.elim0)
  exact (Partial.highEq protectSlot zeroSlot _ _).eqTrans (fixedEq 0 (.equation (.zero ys)))

set_option linter.unusedSimpArgs false in
theorem zeroPrice  {w : Aux.F → Term n}
    (hw : Small w) :
    Der (fun A => highZero (w A)) := by
  let σ (A : Aux.F) : Fin 1 → Term n :=
    Fin.cases (w A) (Fin.elim0)
  have h : ∀ i, Small (fun A => σ A i) :=
    Fin.cases hw (fun i => Fin.elim0 i)
  have p := Der.fixed (σ := σ) (highZeroProof (.var 0)) h
  simp only [highZero,Formula.subst,joinCode,tagTerm,Travel.pair,TreeScan.push,
    History.numberSubst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at p
  exact p

def closeCost (v : Nat × Term n) := Coding.node v.1 (term v.2)

def closeLaw (t : Aux.Num) (v : Nat × Term n) :=
  Formula.eq (.binary Partial.closeCode (val (num t)) (Partial.request v.1 v.2))
    (Partial.encode (Partial.read (atDepth v.1 v.2) t))

theorem closeRules : NumLift.Rules (closeCost (n := n)) closeLaw := by
  have req {v : Aux.F → Nat × Term n} (h : Below (fun A => closeCost (v A))) :
      Small (fun A => Partial.request (v A).1 (v A).2) := by
    unfold closeCost at h
    exact bin .pairCode (numeralSmall h.first) h.second
  constructor
  · intro i v hi hv
    unfold closeCost at hv
    exact (varBound hi hv.first (ns := fun A => (v A).2) hv.second).cert
  · intro v hv
    have start := Equal.binary Partial.closeCode (Equal.fixed (Library.Encode.tag 1 Library.Encode.zero))
      (.refl (req hv))
    exact (start.trans (eqOfDer (zeroPrice (req hv)))).cert
  · intro u v hu hv e
    have start := Equal.binary Partial.closeCode (readTag 2 (readVal (numberPrice hu))).out
      (.refl (req hv))
    unfold closeLaw at e
    exact (start.trans (succBound protectSlot zeroSlot (readVal (numberPrice hu)).out.src
      (req hv) (eqOfDer e))).cert
  · intro u z v hu hz hv e f
    have start := Equal.binary Partial.closeCode (readTag 3 (Reads.binary .pairCode
      (readVal (numberPrice hu)) (readVal (numberPrice hz)))).out (.refl (req hv))
    unfold closeLaw at e f
    exact (start.trans (binBound protectSlot zeroSlot false (readVal (numberPrice hu)).out.src
      (readVal (numberPrice hz)).out.src (req hv) (eqOfDer e) (eqOfDer f))).cert
  · intro u z v hu hz hv e f
    have start := Equal.binary Partial.closeCode (readTag 4 (Reads.binary .pairCode
      (readVal (numberPrice hu)) (readVal (numberPrice hz)))).out (.refl (req hv))
    unfold closeLaw at e f
    exact (start.trans (binBound protectSlot zeroSlot true (readVal (numberPrice hu)).out.src
      (readVal (numberPrice hz)).out.src (req hv) (eqOfDer e) (eqOfDer f))).cert

theorem closeEqBound {d : Aux.F → Nat} {ns : Aux.F → Term n} {t : Aux.F → Aux.Num}
    (hd : Small (fun A => Term.numeral (n := n) (d A))) (hns : Small ns)
    (ht : Below (fun A => (t A).code)) :
    Equal (fun A => .binary Partial.closeCode (val (num (t A))) (Partial.request (d A) (ns A)))
      (fun A => Partial.encode (Partial.read (atDepth (d A) (ns A)) (t A))) :=
  eqOfDer (closeRules.derive t (fun A => (d A,ns A)) ht ((indexBound hd).join hns))

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
