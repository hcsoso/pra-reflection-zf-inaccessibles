import TimeTravelZF.CertificateSessionMinimumSeedFixEntry
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open Program PRLogic PRA Scan Assembly Parameter
open Inaccessible Inaccessible.Induction
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.MinimumBody.Opaque (Codes)
open Dynamic.Session.Seed (routeSchema)
open Uniform (hypotheses width)
open Uniform.Fields (SeedArgs)
open Template (HistoryRow)
open Slot.Launch (Symbols)
open Template.Standard (Admissible)
set_option maxHeartbeats 175000
set_option maxRecDepth 9000
set_option pp.maxSteps 160

variable (b : Setup) (seed : Term 2 → Term 2) (H V : OpenData 33)

open Uniform.Fields
open Inaccessible.Induction.Provenance
open Admission.Verify.Issue.Journal.Return.Blueprint

def routeSpace (k : Nat) := Slot.formulaPeak (routeSchema k) + 1

theorem routeFits (h : routeSpace b.k ≤ b.reserve) :
    Slot.formulaPeak (routeSchema b.k) < b.width :=
  Nat.le_trans h b.reserved

def rootSeedValid :=
  b.seedValid b.fixedArgs b.rootSlots seed (b.z.physicalValid b.k) H

def rootPlan := b.planFor b.fixedArgs b.rootSlots seed H

/-- The same physical arguments are used to compile both templates.
Only the ordinary launch row remains to be supplied at their selected list. -/
theorem reduceChecked (room : routeSpace b.k ≤ b.reserve) (hb : b.preserved)
    (e : Expressible b.scannerProof) (f : Expressible seed)
    (start : ∀ H V, b.rootSeedValid seed H → (b.rootPlan seed H).valid V →
      b.selectedCorrect H V → Nonempty (b.checkedOrdinary seed H V)) :
    (∃ F, Nonempty (Proof [] (Uniform.law (Checked.checker b.k) (Target.statement b.k) F))) ∧
    (∃ F, Nonempty (Proof [] (Uniform.unaryLaw (Checked.checker b.k) (Uniform.atArity (Target.statement b.k)) F))) := by
  refine b.reduceToSeed b.fixedArgs b.rootSlots seed (b.z.physicalValid b.k) hb e f ?_
  intro H V h j good
  obtain ⟨row⟩ := start H V h j good
  exact ⟨⟨b.checkedEntry seed H V (b.routeFits room) row⟩,⟨b.checkedAnswer seed H V⟩⟩

theorem reduceToOrdinary (room : routeSpace b.k ≤ b.reserve) (hb : b.preserved)
    (e : Expressible b.scannerProof) (f : Expressible seed)
    (start : ∀ xs, Encodes xs → Catalogue.Synchronized (searchPorts b.k b.C b.ports xs) b.k →
      ∀ T, Nonempty (b.ordinaryAt xs T)) :
    (∃ F, Nonempty (Proof [] (Uniform.law (Checked.checker b.k) (Target.statement b.k) F))) ∧
    (∃ F, Nonempty (Proof [] (Uniform.unaryLaw (Checked.checker b.k) (Uniform.atArity (Target.statement b.k)) F))) := by
  refine b.reduceChecked seed room hb e f ?_
  intro H V _ _ good
  let xs := (b.screened H).selected V
  exact start xs good.1 good.2 (b.rootSymbols seed xs)

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
