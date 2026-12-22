import TimeTravelZF.CertificateSessionMinimumSeedSelectionLaunch
import TimeTravelZF.CertificateSessionMinimumContextPrefixBatch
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


open Uniform Uniform.Fields
open Inaccessible Inaccessible.Induction
variable (L : Aux.Ctx)

open Inaccessible.Induction.Transfer

/-- Choose a common bound before either template. Both deductions use
    the same catalogue as the external calculation of the gate. -/
theorem withCatalogue (h : reserveFor b.k ≤ b.reserve)
    (compiled : b.C.Fueled b.session) (r : Encodes (catalogue b.raw Index.bodies))
    (e : Expressible b.scannerProof) (f : Expressible seed) :
    ∃ (B : Program 2) (H V : OpenData 33),
      let c := b.install B
      c.seedValid a σ seed v H ∧ (c.jointly a σ seed).valid V ∧
      Catalogue.Synchronized (searchPorts b.k b.C b.ports (catalogue (c.twice H Index.bodies V) Index.bodies)) b.k := by
  obtain ⟨B,fits⟩ := b.commonLimit h
  obtain ⟨U,W,first,last⟩ := (b.install B).templates a σ seed v e f
  exact ⟨B,U,W,first,last,b.synchronizedInput B Index.bodies h compiled fits r U W⟩

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
