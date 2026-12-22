import TimeTravelZF.CertificateSessionMinimumSeedFixReduction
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


/-- Reserve the space for entry deductions before any proof templates
are chosen. This also fixes the unary fuel marker. -/
def configureEntry (k extra : Nat) (C : Codes) (z : Uniform.Fields) (ticket reply : Term 2)
    (orig : Term 29) (xs scan : Term 2) (proof : Term 2 → Term 2) : Setup :=
  { configure k C z ticket reply orig xs scan proof with
    reserve := max (reserveFor k) (max (routeSpace k) extra) }

theorem configureEntryAll (k : Nat) :
    ∃ (C : Codes) (xs : Term 2), Encodes xs ∧
      ∀ extra z ticket reply orig scan proof,
        let b := configureEntry k extra C z ticket reply orig xs scan proof
        ∃ B, (b.install B).preserved ∧ routeSpace k ≤ (b.install B).reserve ∧
          extra ≤ (b.install B).reserve := by
  obtain ⟨C,hC⟩ := uniformCodes k
  obtain ⟨xs,r⟩ := hasInput
  refine ⟨C,xs,r,?_⟩
  intro extra z ticket reply orig scan proof b
  have h : reserveFor b.k ≤ b.reserve := Nat.le_max_left _ _
  have d : max (routeSpace k) extra ≤ b.reserve := Nat.le_max_right _ _
  have c : b.C.Fueled b.session := hC b.session rfl
  obtain ⟨B,hB⟩ := b.commonLimit h
  exact ⟨B,fun H V => ⟨b.keepsBoth B h c r hB H V,b.agreesBoth B h c r hB H V⟩,
    (Nat.max_le.mp d).1,(Nat.max_le.mp d).2⟩

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
