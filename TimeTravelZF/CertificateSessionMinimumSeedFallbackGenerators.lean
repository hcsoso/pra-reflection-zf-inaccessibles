import TimeTravelZF.CertificateSessionMinimumSeedFallbackEntries
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.Fallback
open Program Stopping PRLogic PRA Parameter Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic Dynamic.Session Dynamic.Session.MinimumBody
open Opaque (Codes Tail source fuelWidth opened plug)
open AmbientData.FramePack (readSlot)
open TreeScan.Travel.Inputs
open AddressCode (ctxCode)
open Dynamic.Session.PhysicalLaunch.Switch (Same)
open Slot (peak packedCost)
open Pattern (eval)
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
set_option pp.maxSteps 110

/-- Override the general price generator on the finite fallback list. It
retains the universal semantic specification while admitting closed PRA
proofs at the fixed formulas, even with a variable packed parameter. -/
theorem generators (k : Nat) (L : Aux.Ctx) :
    ∃ C : Codes, (∀ D : Session, D.k = k → C.Fueled D) ∧
      ∀ b : Setup, b.k = k → b.C = C → reserveFor b.k ≤ b.reserve → Nonempty (b.FixedRows L) := by
  obtain ⟨u,h⟩ := GateCode.singleGate
  obtain ⟨c,hc⟩ := Opaque.checkGen (model k)
  obtain ⟨p,hp⟩ := Opaque.physicalGen (model k)
  obtain ⟨t,ht⟩ := Opaque.fuelGen (model k)
  obtain ⟨r,hr⟩ := Opaque.resumeGen (model k)
  let C : Codes := ⟨u,Codes.lift c,Codes.lift p,patch k t L,Codes.lift r⟩
  have kit : Kit C k L := ⟨c,p,r,rfl,rfl,rfl,h,hc,hp,hr,patchAt k t L⟩
  refine ⟨C,?_,?_⟩
  · intro D e f
    subst k
    exact ⟨h,fun _ A _ => hc A,fun _ A _ => hp A,
      fun _ A _ => patchEval D.k t ht L A f,fun _ A _ => hr A⟩
  · intro b e a enough
    have ready : Kit b.C b.k L := by rw [a,e]; exact kit
    exact ⟨fixedRows enough (heads ready enough)⟩

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.Fallback
