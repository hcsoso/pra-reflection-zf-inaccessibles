import TimeTravelZF.CertificateSessionMinimumCommonLimit
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical
open Program PRLogic PRA Scan Assembly Parameter
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.MinimumBody.Opaque (Codes)
open Inaccessible Inaccessible.Induction
open Uniform
set_option maxHeartbeats 750000
set_option maxRecDepth 6500


open Pattern (Slots)
open Template.Standard (Admissible)
open Uniform.Fields (SeedArgs)
namespace Setup

def selectedCorrect (b : Setup) (H V : OpenData 33) :=
  Encodes ((b.screened H).selected V) ∧
    Catalogue.Synchronized (searchPorts b.k b.C b.ports ((b.screened H).selected V)) b.k

def preserved (b : Setup) := ∀ H V, b.selectedCorrect H V

def configure (k : Nat) (C : Codes) (z : Uniform.Fields) (ticket reply : Term 2)
    (orig : Term 29) (xs scan : Term 2) (proof : Term 2 → Term 2) : Setup :=
  ⟨k,C,z,ticket,reply,orig,xs,scan,.zero 2,proof,reserveFor k⟩

theorem configureAll (k : Nat) :
    ∃ (C : Codes) (xs : Term 2), Encodes xs ∧
      ∀ z ticket reply orig scan proof,
        let b := configure k C z ticket reply orig xs scan proof
        ∃ B, (b.install B).preserved := by
  obtain ⟨C,hC⟩ := uniformCodes k
  obtain ⟨xs,r⟩ := hasInput
  refine ⟨C,xs,r,?_⟩
  intro z ticket reply orig scan proof b
  have h : reserveFor b.k ≤ b.reserve := Nat.le_refl _
  have c : b.C.Fueled b.session := hC b.session rfl
  obtain ⟨B,hB⟩ := b.commonLimit h
  exact ⟨B,fun H V => ⟨b.keepsBoth B h c r hB H V,b.agreesBoth B h c r hB H V⟩⟩

variable (b : Setup) (a : SeedArgs) (σ : Slots 2 29) (seed : Term 2 → Term 2)

def initialCases (H V : OpenData 33) :=
  Nonempty ((b.screened H).entryAt a σ seed V) ∧
  Nonempty ((b.screened H).answerAt a σ seed V)

theorem reduceToSeed (v : Admissible hypotheses σ Uniform.width)
    (hb : b.preserved) (e : Expressible b.scannerProof) (f : Expressible seed)
    (start : ∀ H V, b.seedValid a σ seed v H → (b.planFor a σ seed H).valid V →
      b.selectedCorrect H V → b.initialCases a σ seed H V) :
    (∃ F, Nonempty (Proof [] (law (Checked.checker b.k) (Target.statement b.k) F))) ∧
    (∃ F, Nonempty (Proof [] (unaryLaw (Checked.checker b.k) (atArity (Target.statement b.k)) F))) := by
  obtain ⟨H,V,h,j⟩ := b.templates a σ seed v e f
  obtain ⟨⟨entry⟩,⟨answer⟩⟩ := start H V h j (hb H V)
  exact ⟨⟨_,⟨b.finish a σ seed v H V h j entry answer⟩⟩,
    ⟨_,⟨b.finishCanonical a σ seed v H V h j entry answer⟩⟩⟩

end Setup
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical
