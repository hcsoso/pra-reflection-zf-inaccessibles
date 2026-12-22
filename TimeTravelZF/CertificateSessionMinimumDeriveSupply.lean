import TimeTravelZF.CertificateSessionMinimumDerivePolicy
import TimeTravelZF.CertificateDynamicReturn
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
open Program PRLogic
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n : Nat} {u v : Slot 2 → Program 3} {q : Slot 2 → Program 1}
variable {x i z : Slot 2 → Term n}

def supply (k : Nat) (hq : Head q) (hu : Head u) (hv : Head v)
    (hx : Item x) (hi : Item i) (hz : Item z) :
    Law (fun S => observedSupply k (q S) (u S) (v S) (x S) (i S) (z S)) := by
  derive_shared

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared