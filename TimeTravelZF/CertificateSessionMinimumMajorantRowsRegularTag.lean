import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularLeaf
import TimeTravelZF.CertificateSessionMinimumMajorantRowsAtom
import TimeTravelZF.CertificateSessionMinimumMajorantRowsSignatureBase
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

open Arithmetic.Certificate (program)
open Arithmetic.Certificate.GateCode (Generates)
open TreeScan.Library.Encode (val)
open Source.Quote (form)
open Script.Scan

open Service.Least (verified)
open Cert.Vault.Correspondence (agreement)
open Cert (pointer)
open NumericLift (rebuild castLink)
open Script.Scan TreeScan.Travel.Grid
open TreeScan.Library
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Arithmetic.Certificate.Majorant.Lift (Syntax Plan)
open Arithmetic.Certificate (term)
namespace RegularLift
variable {c d f h x y a u w z i j labels log bound : Term n}

attribute [local irreducible] Arithmetic.Certificate.term
open Arithmetic.Certificate (args program)

theorem unaryEq (p : Program 1) {u v : Aux.F → Term n} (h : Equal u v) :
    Equal (fun A => .unary p (u A)) (fun A => .unary p (v A)) := by
  let xs (A : Aux.F) : Fin 1 → Term n := Fin.cases (u A) Fin.elim0
  let ys (A : Aux.F) : Fin 1 → Term n := Fin.cases (v A) Fin.elim0
  exact Equal.replace (u := xs) (v := ys) (f := fun _ => p) (.constant _)
    (.refl (Place.one p h.src)) (Fin.cases h (fun i => Fin.elim0 i))

theorem parts {f : Program 2} {u v : Aux.F → Program 2}
    (h : Priced (fun A => f.apply₂ (u A) (v A))) : Priced u ∧ Priced v := by
  change Below (fun A => Coding.node 3 (Coding.node 2 (Coding.node (Arithmetic.Certificate.program f)
    (Coding.node (Arithmetic.Certificate.program (u A)) (Coding.node (Arithmetic.Certificate.program (v A)) 0))))) at h
  exact ⟨h.second.second.second.first,h.second.second.second.second.first⟩

theorem tagDer {u : Aux.F → Aux.F} {j : Nat} (hu : Syntax u)
    (hj : ∀ A, Lift.tag (u A) = j) :
    Der (fun A => .eq (hd (val (n := n) (form (u A)))) (.numeral j)) := by
  obtain ⟨g,h,p⟩ := LiftRows.tagRead (n := n) hu hj
  have m := unaryEq .leftCode (unaryEq .pred p)
  let ρ (A : Aux.F) : Fin 1 → Term n := Fin.cases (g A) Fin.elim0
  have ht : ∀ i, Small (fun A => ρ A i) := Fin.cases h (fun i => Fin.elim0 i)
  have goal := Der.fixed (σ := ρ) (headEq (.numeral j) (.var 0)) ht
  simp only [hd,Formula.subst,Term.subst_unary,Term.subst_binary,History.numberSubst,Term.subst] at goal
  exact (m.trans (z := fun _ => .numeral j) ⟨m.dst,.constant _,goal⟩).cert

theorem tailValue {u w : Aux.F → Program 2}
    (h : Priced (fun A => Lowering.fixed 5 (pairCode.apply₂ (u A) (w A)))) :
    Equal (fun A => rhs (val (n := n) (Lowering.fixed 5 (pairCode.apply₂ (u A) (w A)))))
      (fun A => val (w A)) := by
  have h' := parts (SignatureCost.price h)
  have p := (readTag 5 (Reads.binary .pairCode (readVal (n := n) h'.1) (readVal h'.2))).out
  have m := unaryEq .rightCode (unaryEq .rightCode (unaryEq .pred p))
  let ρ (A : Aux.F) : Fin 2 → Term n := Fin.cases (val (u A)) (Fin.cases (val (w A)) Fin.elim0)
  have ht : ∀ i, Small (fun A => ρ A i) :=
    Fin.cases (readVal h'.1).out.src (Fin.cases (readVal h'.2).out.src (fun i => Fin.elim0 i))
  have goal := Der.fixed (σ := ρ) (ProofTree.rightField 5 (.var 0) (.var 1)) ht
  simp only [rhs,tl,tagTerm,Travel.pair,Formula.subst,Term.subst_unary,Term.subst_binary,
    History.numberSubst,Term.subst] at goal
  exact m.trans ⟨m.dst,(readVal h'.2).out.src,goal⟩

theorem keepDer {u : Aux.F → Aux.F} {σ : Aux.F → Nat → Aux.Num} {j : Nat}
    (hu : Syntax u) (hs : Syntax (fun A => (u A).substN (σ A))) (hj : ∀ A, Lift.tag (u A) = j) :
    Der (fun A => keep j (val (n := n) (form ((u A).substN (σ A)))) (val (form (u A)))) := by
  by_cases small : j ≤ 4
  · have eq (A : Aux.F) : (u A).substN (σ A) = u A := by
      have e := show Lift.tag (u A) ≤ 4 from by rw [hj]; exact small
      cases q : u A <;> rw [q] at e <;> first | rfl | simp [Lift.tag] at e
    simp only [keep,ite_eq_left small,eq]
    exact (readVal (codePrice hu)).out.cert
  by_cases row : j = 5
  · have shape : ∀ A, ∃ p : Program 2 × Program 2 × Program 2,
        form ((u A).substN (σ A)) = Lowering.fixed 5 (pairCode.apply₂ p.1 p.2.2) ∧
        form (u A) = Lowering.fixed 5 (pairCode.apply₂ p.2.1 p.2.2) := by
      intro A
      have e := (hj A).trans row
      cases q : u A <;> rw [q] at e <;> first | exact ⟨⟨_,_,_⟩,rfl,rfl⟩ | simp [Lift.tag] at e
    let p A := Classical.choose (shape A)
    have before := codePrice hs
    have after := codePrice hu
    have l A : form ((u A).substN (σ A)) = Lowering.fixed 5 (pairCode.apply₂ (p A).1 (p A).2.2) :=
      (Classical.choose_spec (shape A)).1
    have r A : form (u A) = Lowering.fixed 5 (pairCode.apply₂ (p A).2.1 (p A).2.2) :=
      (Classical.choose_spec (shape A)).2
    simp only [keep,ite_eq_right small,ite_eq_left row,l,r] at before after ⊢
    exact ((tailValue before).trans (tailValue after).symm).cert
  simp only [keep,ite_eq_right small,ite_eq_right row]
  exact (readVal (codePrice hu)).out.cert

end RegularLift

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
