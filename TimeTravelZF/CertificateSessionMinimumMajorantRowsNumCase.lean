import TimeTravelZF.CertificateSessionMinimumMajorantRowsNumPrice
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

theorem pull {f : Aux.F → Nat} {r : Aux.F → Aux.F}
    (h : Below f) (hr : NegLift.Syntax r) : Below (fun A => f (r A)) := by
  obtain ⟨g,hg⟩ := h
  exact (hr.apply g).congr (fun A => hg (r A))

theorem branches {X : Aux.F → Formula n} (P : Aux.F → Prop)
    (yes : ∀ r : Aux.F → Aux.F, NegLift.Syntax r → (∀ A, P (r A)) → Der (fun A => X (r A)))
    (no : ∀ r : Aux.F → Aux.F, NegLift.Syntax r → (∀ A, ¬ P (r A)) → Der (fun A => X (r A))) :
    Der X := by
  classical
  have run (Q : Aux.F → Prop) (a : Aux.F) (ha : Q a)
      (h : ∀ r : Aux.F → Aux.F, NegLift.Syntax r → (∀ A, Q (r A)) → Der (fun A => X (r A))) :
      ∃ f : Bound, ∀ A, Q A → Achieves (X A) (f.run (formulaCode A)) := by
    let r (A : Aux.F) := if Q A then A else a
    have hr : NegLift.Syntax r := by
      refine ⟨.floor (formulaCode a),fun A => ?_⟩
      change formulaCode (r A) ≤ max _ _
      unfold r; split
      · exact Nat.le_max_right ..
      · exact Nat.le_max_left ..
    obtain ⟨p,⟨f,hf⟩⟩ := h r hr (fun A => by unfold r; split <;> assumption)
    refine ⟨f,fun A hA => ?_⟩
    have out : Achieves (X (r A)) (f.run (formulaCode A)) := ⟨_,hf A⟩
    rwa [show r A = A by simp [r,hA]] at out
  have same : NegLift.Syntax id := ⟨.same,fun _ => Nat.le_refl _⟩
  by_cases e : ∃ A, P A
  · obtain ⟨a,ha⟩ := e
    by_cases d : ∃ A, ¬ P A
    · obtain ⟨b,hb⟩ := d
      obtain ⟨f,hf⟩ := run P a ha yes
      obtain ⟨g,hg⟩ := run (fun A => ¬ P A) b hb no
      apply Achieves.family (b := fun A => (f.sup g).run (formulaCode A)) _ ⟨f.sup g,fun _ => Nat.le_refl _⟩
      intro A
      by_cases q : P A
      · exact (hf A q).mono (Nat.le_max_left ..)
      · exact (hg A q).mono (Nat.le_max_right ..)
    · exact yes id same (fun A => Classical.byContradiction (fun l => d ⟨A,l⟩))
  · exact no id same (fun A l => e ⟨A,l⟩)

theorem sumEq {i j : Aux.F → Nat} (hi : Below i) (hj : Below j) :
    Equal (fun A => Term.binary (n := n) .add (.numeral (i A)) (.numeral (j A)))
      (fun A => .numeral (i A + j A)) := by
  apply eqOfDer
  let X (m x : Nat) := Formula.eq (Term.binary (n := n) .add (.numeral x) (.numeral m)) (.numeral (x+m))
  refine natDer id X ?_ ?_ (i := j) (v := i) hj hi
  · intro x hx
    let σ (A : Aux.F) : Fin 1 → Term n := Fin.cases (.numeral (x A)) Fin.elim0
    have h : ∀ l, Small (fun A => σ A l) := Fin.cases (numeralSmall hx) (fun i => Fin.elim0 i)
    have q := Der.fixed (σ := σ) (addZero (.var 0)) h
    simp only [Formula.subst,Term.subst_zero,Term.subst_binary,Term.subst] at q
    exact q
  · intro m x hm hx ih
    let σ (A : Aux.F) : Fin 2 → Term n := Fin.cases (.numeral (x A)) (Fin.cases (.numeral (m A)) Fin.elim0)
    have h : ∀ l, Small (fun A => σ A l) :=
      Fin.cases (numeralSmall hx) (Fin.cases (numeralSmall hm) (fun i => Fin.elim0 i))
    have q := Der.fixed (σ := σ) (addSucc (.var 0) (.var 1)) h
    simp only [Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst] at q
    unfold X at ih
    exact ((eqOfDer q).trans (unaryEqual .succ (eqOfDer ih))).cert

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
