import TimeTravelZF.CertificateSessionMinimumPhysicalLaunch

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical
open Program PRLogic PRA Scan Assembly Parameter
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.MinimumBody.Opaque (Codes)
open Inaccessible Inaccessible.Induction
open Uniform
set_option maxHeartbeats 750000
set_option maxRecDepth 6500

/-- The two proposed proof codes can be arbitrary here. The row proved
    below uses exactly the programs selected by the checks. -/
structure Setup where
  k : Nat
  C : Codes
  z : Uniform.Fields
  ticket : Term 2
  reply : Term 2
  orig : Term 29
  raw : Term 2
  scan : Term 2
  restart : Program 2
  scannerProof : Term 2 → Term 2
  reserve : Nat

namespace Setup
variable (b : Setup)

def ports : Slot.Ports :=
  Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.ports
    ⟨.zero,.zero,.zero,fun _ => .zero,max b.reserve (capacity b.k).width⟩ b.ticket b.reply

theorem space : (capacity b.k).width ≤ b.ports.minimumArity := Nat.le_max_right _ _

def rest := forward b.k b.C b.ports b.z b.space
def back := backward b.k b.C b.ports b.z b.space

def valid (F : OpenData 33) :=
  Prepared b.k b.C b.ports b.z b.rest b.back b.orig F b.scan b.scannerProof

def body (F : OpenData 33) :=
  let chosen := picked b.k b.C b.ports b.z b.rest b.back b.restart F b.raw
  let service := scanning b.k b.C b.ports b.z b.rest b.back b.orig b.scan b.scannerProof
  actualLog b.k b.C b.ports b.z service chosen

variable {b} {F : OpenData 33}

def opened (h : b.valid F) : (b.body F).OpenCase b.k :=
  Physical.launch b.k b.C b.ports b.z b.orig b.restart F b.raw b.space b.scan b.scannerProof
    (fun _ => rfl) h

def escape (h : b.valid F) :=
  (b.body F).escapeProof b.k ((b.body F).closeReturn b.k (opened h))

theorem existsEscape (e : Expressible b.scannerProof) :
    ∃ F, b.valid F ∧ Nonempty ((b.body F).OpenCase b.k) := by
  obtain ⟨F,h⟩ := prepare b.k b.C b.ports b.z b.rest b.back b.orig b.scan b.scannerProof e
  exact ⟨F,h,⟨opened (b := b) h⟩⟩

def plan (h : b.valid F) (start : (b.body F).Launch b.k) :=
  (b.body F).controllerPlan b.k (Template.Boot.edgeOk b.k Uniform.width (b.body F).symbol)
    start ((b.body F).closeReturn b.k (opened h))

def arbitraryArity (h : b.valid F) (start : (b.body F).Launch b.k) :
    Proof [] (law (Checked.checker b.k) (Target.statement b.k) (plan h start).binaryProgram) :=
  (plan h start).arbitraryArity ((b.body F).priceOk b.k _ _) ((b.body F).propertyOk b.k _ _)
    ((b.body F).startProof b.k (Template.Boot.edgeOk b.k Uniform.width (b.body F).symbol) start).check
    (escape h).check

def canonical (h : b.valid F) (start : (b.body F).Launch b.k) :
    Proof [] (unaryLaw (Checked.checker b.k) (atArity (Target.statement b.k))
      (plan h start).generator) :=
  (b.body F).checkedGenerator b.k start (opened h)

end Setup
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical
