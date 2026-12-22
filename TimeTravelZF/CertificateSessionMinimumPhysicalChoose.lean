import TimeTravelZF.CertificateSessionMinimumPhysicalReady

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open Program PRLogic PRA Parameter
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.MinimumBody
open Opaque.Restart (plan Bound chosenEq)
open Pattern (eval)
open AddressCode (ctxCode)
open Candidate.Bounded (search)
set_option maxHeartbeats 180000
set_option maxRecDepth 7000

variable (b : Setup) (B : Program 2)

def scheme := Opaque.Restart.plan b.width b.session (.var (n := 33) 2) (.var 1) (.var 0)
  b.C (Inaccessible.Induction.language b.k)

/-- The search program is determined before the proposed list is tested. -/
def install := { b with restart := search b.scheme B }

def selected (F : OpenData 33) :=
  picked b.k b.C b.ports b.z b.rest b.back b.restart F b.raw

def bounded (h : reserveFor b.k ≤ b.reserve) (F : OpenData 33) (ρ : Fin 2 → Nat) (A : Aux.F) :=
  Bound b.scheme (b.ready h) (.var 2) (.var 1) (.var 0) B A
    (eval ρ (param b.k b.C F.build b.raw))

theorem retains (h : reserveFor b.k ≤ b.reserve) (F : OpenData 33)
    (compiled : b.C.Fueled b.session) {ρ : Fin 2 → Nat} {Γ : Aux.Ctx}
    (raw : eval ρ b.raw = ctxCode Γ)
    (ok : ∀ A ∈ Γ, b.bounded B h F ρ A) :
    eval ρ ((b.install B).selected F) = ctxCode Γ :=
  chosenEq (D := b.session) (C := b.C) (d := b.width) (m := 33) (.var 2) (.var 1) (.var 0) (Inaccessible.Induction.language b.k) B F.build b.raw
    (b.ready h) rfl compiled raw (fun A _ => b.priced h A) ok

theorem compatible (F : OpenData 33) : (b.install B).valid F ↔ b.valid F := Iff.rfl

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
