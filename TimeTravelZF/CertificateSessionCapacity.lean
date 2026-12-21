import TimeTravelZF.CertificateSessionExcludeSets
import TimeTravelZF.CertificateLoadCapacity

set_option autoImplicit false
namespace TimeTravelZF
open Arithmetic.Certificate.Parameter
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded

namespace Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session

structure SessionRoom (k : Nat) (slot : Slot 2) : Prop where
  sets : ReturnRoom k slot
  cut : RightRoom k slot
  witness : WitnessRoom k slot
  unpack : UnpackRoom k slot
  restriction : RestrictionRoom k slot
  reentry : ReentryRoom k slot
  pairs : Slot.formulaPeak (pairLaw k (n := 10) (fun i => .var i)) < slot.arity
  retention : TagRun.Fits k slot

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
def sessionCapacity (k : Nat) : Capacity (SessionRoom k) := by derive_capacity

end Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session

open Dynamic.Session
namespace Arithmetic.Certificate.Parameter.Slot.Ports

def sized (P : Ports) (k : Nat) : Ports :=
  { P with minimumArity := max P.minimumArity (sessionCapacity k).width }

theorem fitsSession (P : Ports) (k d : Nat)
    (h : (sessionCapacity k).width ≤ P.minimumArity) : SessionRoom k (P.slots k d) :=
  (sessionCapacity k).fits _ (Nat.le_trans h
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))

end Arithmetic.Certificate.Parameter.Slot.Ports

namespace Arithmetic.Certificate.Uniform.Fields
open Parameter.Slot (Ports)

theorem sessionRoom (z : Fields) (k : Nat) (P : Ports) :
    SessionRoom k (z.frame k (P.sized k).guarded) :=
  Ports.fitsSession (z.bind k (P.sized k).guarded) k (frameWidth k)
    (Nat.le_max_right P.minimumArity (sessionCapacity k).width)

end Arithmetic.Certificate.Uniform.Fields
end TimeTravelZF