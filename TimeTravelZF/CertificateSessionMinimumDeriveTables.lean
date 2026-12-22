import TimeTravelZF.CertificateSessionMinimumDeriveClient
import TimeTravelZF.CertificateSessionControllerTables

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
open Program PRLogic
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session
variable {u v : Slot 2 → Program 3}
set_option maxHeartbeats 600000

def sendTable (k : Nat) (hu : Head u) (hv : Head v) :
    Head (fun S => controllerSend k (u S) (v S)) := by
  derive_shared

def replyTable (k : Nat) (hu : Head u) (hv : Head v) :
    Head (fun S => controllerReply k (u S) (v S)) := by
  derive_shared

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
