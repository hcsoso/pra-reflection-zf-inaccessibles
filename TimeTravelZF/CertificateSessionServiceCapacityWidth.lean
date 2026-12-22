import TimeTravelZF.CertificateSessionServiceCapacityDerive
import TimeTravelZF.CertificateSessionPairLeftArm
import TimeTravelZF.CertificateSessionPairModeArm
import TimeTravelZF.CertificateSessionFifthArm

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Certificate.Parameter

structure ServiceBranchRoom (k : Nat) (slot : Slot 2) where
  special : SpecialRoom k slot
  regular : RegularRoom k slot
  left : PairLeftRoom k slot
  right : PairRightRoom k slot
  fifth : FifthRoom k slot

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
def serviceCapacity (k : Nat) : Capacity (ServiceBranchRoom k) := by
  derive_service_capacity

def serviceWidth (k : Nat) := (serviceCapacity k).width

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session
