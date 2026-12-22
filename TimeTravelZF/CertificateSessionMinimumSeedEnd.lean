import TimeTravelZF.CertificateSessionMinimumSeedMinimum
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open Program PRLogic PRA Parameter
open Pattern (Slots extend)
open Uniform (hypotheses width)
open Uniform.Fields (SeedArgs servicePorts)
open Template.Standard (Admissible)
set_option maxHeartbeats 950000
set_option maxRecDepth 9000
set_option pp.maxSteps 140

variable (b : Setup) (a : SeedArgs) (σ : Slots 2 29) (seed : Term 2 → Term 2)


variable (v : Admissible hypotheses σ Uniform.width) (H V : OpenData 33)

def planFor := (b.screened H).jointly a σ seed

theorem templates (e : Expressible b.scannerProof) (f : Expressible seed) :
    ∃ U W, b.seedValid a σ seed v U ∧ (b.planFor a σ seed U).valid W := by
  obtain ⟨U,h⟩ := b.existsTemplate a σ seed v e f
  obtain ⟨W,j,_⟩ := (b.screened U).both (extend (extend σ))
    ((b.screened U).seedAssumptions a) seed e f
  exact ⟨U,W,h,j⟩

def beginHistory (first : b.seedValid a σ seed v H)
    (entry : (b.screened H).entryAt a σ seed V)
    (answer : (b.screened H).answerAt a σ seed V) :
    ((b.planFor a σ seed H).body V).Launch b.k :=
  (b.screened H).firstCase a σ seed V v entry (b.firstMinimum a σ seed v H V first) answer

def finish (first : b.seedValid a σ seed v H) (last : (b.planFor a σ seed H).valid V)
    (entry : (b.screened H).entryAt a σ seed V)
    (answer : (b.screened H).answerAt a σ seed V) :=
  arbitraryArity last (b.beginHistory a σ seed v H V first entry answer)

def finishCanonical (first : b.seedValid a σ seed v H) (last : (b.planFor a σ seed H).valid V)
    (entry : (b.screened H).entryAt a σ seed V)
    (answer : (b.screened H).answerAt a σ seed V) :=
  canonical last (b.beginHistory a σ seed v H V first entry answer)

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
