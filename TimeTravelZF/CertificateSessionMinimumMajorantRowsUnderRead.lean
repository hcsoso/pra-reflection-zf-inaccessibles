import TimeTravelZF.CertificateSessionMinimumMajorantRowsNumClose
import TimeTravelZF.CertificateSessionMinimumMajorantRowsUnderFill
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


def fillCost (x : Nat × Term n × Term n) := Coding.node x.1 (Coding.node (term x.2.1) (term x.2.2))

def active (x : Nat × Term n × Term n) (t : Aux.Num) :=
  Partial.read (atDepth (x.1+1) x.2.2) t

def fillLaw (t : Aux.Num) (x : Nat × Term n × Term n) :=
  Formula.eq (.binary fillCode (Partial.encode (active x t)) (Partial.request x.1 x.2.1))
    (Partial.encode (Partial.fill x.1 x.2.1 (active x t)))

theorem fillRules : NumLift.Rules (fillCost (n := n)) fillLaw := by
  constructor
  · intro i x hi hx
    unfold fillCost at hx
    exact (varFilled hi hx.first (v := fun A => (x A).2.1) (z := fun A => (x A).2.2)
      hx.second.first hx.second.second).cert
  · intro x hx
    unfold fillCost at hx
    exact keepBound (a := fun _ => .zero) (Below.constant _)
      (bin .pairCode (numeralSmall hx.first) (y := fun A => (x A).2.1) hx.second.first)
  · intro u x _ hx e
    unfold fillCost at hx
    unfold fillLaw at e
    exact (single (v := fun A => (x A).2.1) (l := fun A => active (x A) (u A))
      hx.first hx.second.first (eqOfDer e)).cert
  · intro u w x _ _ hx e f
    unfold fillCost at hx
    unfold fillLaw at e f
    exact (double false (v := fun A => (x A).2.1) (l := fun A => active (x A) (u A))
      (r := fun A => active (x A) (w A)) hx.first hx.second.first (eqOfDer e) (eqOfDer f)).cert
  · intro u w x _ _ hx e f
    unfold fillCost at hx
    unfold fillLaw at e f
    exact (double true (v := fun A => (x A).2.1) (l := fun A => active (x A) (u A))
      (r := fun A => active (x A) (w A)) hx.first hx.second.first (eqOfDer e) (eqOfDer f)).cert

theorem filled {t : Aux.F → Aux.Num} (hd : Below d) (hv : Small v) (hz : Small z) (ht : NumLift.Size t) :
    Fills d v (fun A => Partial.read (atDepth (d A+1) (z A)) (t A)) :=
  eqOfDer (fillRules.derive t (fun A => (d A,v A,z A)) ht (hd.join (hv.join hz)))

def ReadAgree (n : Nat) : Prop :=
  ∀ {ν μ : Aux.F → Nat → E n} {t : Aux.F → Aux.Num}, NumLift.Size t →
    (∀ r : Aux.F → Aux.F, NegLift.Syntax r → ∀ i : Aux.F → Nat, Below i →
      Equal (fun A => Partial.encode (ν (r A) (i A))) (fun A => Partial.encode (μ (r A) (i A)))) →
    Equal (fun A => Partial.encode (Partial.read (ν A) (t A))) (fun A => Partial.encode (Partial.read (μ A) (t A)))

theorem readBound (agree : ReadAgree n) {t : Aux.F → Aux.Num}
    (hd : Below d) (hv : Small v) (hz : Small z) (ht : NumLift.Size t) :
    Equal (fun A => .binary fillCode (.binary Partial.closeCode (val (num (t A)))
        (Partial.request (d A+1) (z A))) (Partial.request (d A) (v A)))
      (fun A => .binary Partial.closeCode (val (num (t A))) (Partial.request (d A) (TreeScan.push (v A) (z A)))) := by
  have a := closeEqBound (d := fun A => d A+1) (numeralSmall (hd.apply .next)) hz ht
  have b := closeEqBound (numeralSmall hd) (bin .nodeCode hv hz) ht
  have c := filled hd hv hz ht
  have p := (Equal.binary fillCode a (.refl (bin .pairCode (numeralSmall hd) hv))).trans c
  have q := p.changeRight (z := fun A => Partial.encode (Partial.read
    (Partial.fill (d A) (v A) ∘ atDepth (d A+1) (z A)) (t A)))
    (fun A => congrArg Partial.encode (Partial.fillRead _ _ _ _))
  refine q.trans (Equal.trans ?_ b.symm)
  exact agree (ν := fun A => Partial.fill (d A) (v A) ∘ atDepth (d A+1) (z A))
    (μ := fun A => atDepth (d A) (TreeScan.push (v A) (z A))) ht
    (fun r hr i hi => slotSame hi (pull hd hr) (v := fun A => v (r A)) (z := fun A => z (r A))
      (pull hv hr) (pull hz hr))

theorem extend {w : Aux.F → Term n} (hw : Small w) (hv : Small v) :
    Equal (fun A => TreeScan.push (v A) (Env.nums (w A)))
      (fun A => Env.nums (Env.extended true (w A) (v A))) := by
  let σ (A : Aux.F) : Fin 2 → Term n := Fin.cases (w A) (Fin.cases (v A) Fin.elim0)
  have h : ∀ i, Small (fun A => σ A i) := Fin.cases hw (Fin.cases hv (fun i => Fin.elim0 i))
  have e := Der.fixed (σ := σ) (Proof.conjRight (Env.extendEq true (.var 0) (.var 1))).symmEq h
  simp only [Formula.subst,Env.nums,Env.extended,TreeScan.push,Term.subst_unary,Term.subst_binary,
    Term.subst,ite_true] at e
  exact eqOfDer e

theorem binder (agree : ReadAgree n) {x w : Aux.F → Term n} {t : Aux.F → Aux.Num}
    (hd : Small (fun A => Term.numeral (n := n) (d A))) (hx : Small x) (hw : Small w) (ht : NumLift.Size t) :
    Equal (fun A => .binary fillCode (termLabel (d A+1) (w A) (t A)) (Partial.request (d A) (x A)))
      (fun A => termLabel (d A) (Env.extended true (w A) (x A)) (t A)) := by
  have hz : Small (fun A => Env.nums (w A)) := un .rightCode (un _ hw)
  exact (readBound agree (indexBound hd) hx hz ht).trans
    (Equal.binary Partial.closeCode (.refl (readVal (numberPrice ht)).out.src)
      (Equal.binary .pairCode (.refl hd) (extend hw hx)))

end Under

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
