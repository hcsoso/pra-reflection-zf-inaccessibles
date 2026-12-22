import TimeTravelZF.CertificateSessionMinimumDeriveClient
import TimeTravelZF.CertificateSessionWaitingReload
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
open Program PRLogic
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n : Nat} {u v : Slot 2 → Program 3} {q : Slot 2 → Program 1}
variable {x i z : Slot 2 → Term n}

variable {r s : Slot 2 → Program 1} {scan : Slot 2 → Program 3}
set_option maxHeartbeats 800000

def machine (k : Nat) (r s q : Slot 2 → Program 1) (u v scan : Slot 2 → Program 3)
    (S : Slot 2) : Session :=
  ⟨k,r S,s S,.zero 1,q S,u S,v S,scan S,.zero 2⟩

def waiting (k : Nat) (hr : Head r) (hs : Head s) (hq : Head q)
    (hu : Head u) (hv : Head v) (hc : Head scan)
    (hx : Item x) (hi : Item i) (hz : Item z) :
    Law (fun S => (machine k r s q u v scan S).waitingState (x S) (i S) (z S)) := by
  dsimp only [Session.waitingState,Session.waitingReturn,Session.active,Session.nextRow,
    Session.waitingQueue,Session.nextLabels,Session.reloaded,Session.qAt,Session.policy,
    Session.branchLoad,machine]
  derive_shared

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
