import TimeTravelZF.CertificateSessionMinimumDerivePolicy
import TimeTravelZF.CertificateDynamicRegister
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
open Program PRLogic
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n : Nat} {u v : Slot 2 → Program 3} {q : Slot 2 → Program 1}
variable {x i z : Slot 2 → Term n}

variable {r s : Slot 2 → Program 1} {scan : Slot 2 → Program 3}
set_option maxHeartbeats 800000

def activeState (k : Nat) (hr : Head r) (hs : Head s) (hq : Head q)
    (hu : Head u) (hv : Head v) (hc : Head scan)
    (hx : Item x) (hi : Item i) (hz : Item z) :
    Law (fun S => state (r S) (s S) k (q S) (u S) (v S) (scan S) (x S) (i S) (z S)) := by
  derive_shared

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared