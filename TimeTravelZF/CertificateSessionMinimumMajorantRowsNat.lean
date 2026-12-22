import TimeTravelZF.CertificateSessionMinimumMajorantRowsNumPlan
import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementQuote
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

theorem natDer {V : Type} (cost : V → Nat) (X : Nat → V → Formula n)
    (base : ∀ v : Aux.F → V, Below (fun A => cost (v A)) → Der (fun A => X 0 (v A)))
    (step : ∀ (i : Aux.F → Nat) (v : Aux.F → V), Below i → Below (fun A => cost (v A)) →
      Der (fun A => X (i A) (v A)) → Der (fun A => X (i A + 1) (v A)))
    {i : Aux.F → Nat} {v : Aux.F → V} (hi : Below i) (hv : Below (fun A => cost (v A))) :
    Der (fun A => X (i A) (v A)) := by
  let size (p : Nat × V) := max p.1 (cost p.2)
  let child (p q : Nat × V) := p.1 = q.1 + 1 ∧ q.2 = p.2
  let Z (p : Nat × V) := X p.1 p.2
  have a := stepFamilies size child Z (fun p => p.1 = 0) (by
    intro d eq h _
    simp only [Z,eq]
    exact base (fun A => (d A).2) (h.congr (fun _ => Nat.le_max_right ..)))
  have b := stepFamilies size child Z (fun p => 0 < p.1) (by
    intro d eq h ih
    let r A := (d A).1 - 1
    have e (A : Aux.F) : (d A).1 = r A + 1 := (Nat.sub_add_cancel (eq A)).symm
    have k : Below r := h.congr (fun _ => Nat.le_trans (Nat.sub_le ..) (Nat.le_max_left ..))
    have l := ih (fun A => (r A,(d A).2)) (fun A => ⟨e A,rfl⟩)
    change Der (fun A => X (d A).1 (d A).2)
    rw [show (fun A => X (d A).1 (d A).2) = (fun A => X (r A + 1) (d A).2) from
      funext (fun A => congrArg (fun i => X i (d A).2) (e A))]
    exact step r (fun A => (d A).2) k (h.congr (fun _ => Nat.le_max_right ..)) l)
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  have grow (p q : Nat × V) (h : child p q) : size q ≤ Bound.same.run (size p) := by
    change max q.1 (cost q.2) ≤ max p.1 (cost p.2)
    rw [h.1,h.2]
    exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_succ _) (Nat.le_max_left ..),Nat.le_max_right ..⟩
  obtain ⟨b,hb⟩ := inductionBound size Prod.fst child Z (fun _ => Nat.le_max_left ..)
    (fun _ _ e => Nat.le_of_eq e.1.symm) .same grow (f.sup g) (by
      intro p b le h
      by_cases t : p.1 = 0
      · exact (hf p t b le h).mono (Nat.le_max_left ..)
      · exact (hg p (Nat.pos_of_ne_zero t) b le h).mono (Nat.le_max_right ..))
  exact Achieves.family (fun A => hb (i A,v A)) ((hi.envelope hv).apply b)

theorem numeralSmall {i : Aux.F → Nat} (h : Below i) :
    Small (fun A => Term.numeral (n := n) (i A)) := by
  obtain ⟨g,hg⟩ := uniformBound (term (n := n))
    (fun x z => term (.unary .succ x) = z) (by
      intro x hx
      exact ⟨_,un .succ hx,fun _ => rfl⟩)
  let b := term (Term.zero (n := n))
  have est (j : Nat) : term (Term.numeral (n := n) j) ≤ g.iter j b := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      obtain ⟨z,hz,rfl⟩ := hg (.numeral j)
      exact Nat.le_trans hz (g.mono ih)
  exact (h.apply (g.repeatAt (.floor b) .same)).congr
    (fun A => Nat.le_trans (est _) (g.iterMono (Nat.le_max_left ..) _))

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
