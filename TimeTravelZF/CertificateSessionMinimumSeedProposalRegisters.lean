import TimeTravelZF.CertificateSessionMinimumSeedProposalVisible
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared.Visible
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic Dynamic.Session
variable {n m : Nat} {S T : Slot 2}
variable {A B : Slot 2 → Formula n}
set_option maxHeartbeats 560000
set_option maxRecDepth 6500
set_option pp.maxSteps 160

variable (k : Nat) {r s t q : Slot 2 → Program 1} {u v c : Slot 2 → Program 3}
def device (k : Nat) (r s t q : Slot 2 → Program 1) (u v c : Slot 2 → Program 3)
    (S : Slot 2) : Session := ⟨k,r S,s S,t S,q S,u S,v S,c S,.zero 2⟩

local notation "D" => device k r s t q u v c

def registeredAt (hr : Head r) (hs : Head s) (hq : Head q)
    (hu : Head u) (hv : Head v) (hc : Head c) (a y j : Term n) :
    Law (fun S => (D S).registeredAt a y j) := by
  dsimp only [Session.registeredAt,Session.branchSpec,Session.qAt,Session.policy,device]
  derive_shared

def missing (hr : Head r) (hq : Head q) (hu : Head u) (hv : Head v)
    (a j : Term n) : Law (fun S => (D S).missed a j) := by
  dsimp only [Session.missed,Session.policy,device]
  derive_shared

def registeredHead (hr : Head r) (hq : Head q) (hu : Head u) (hv : Head v)
    (a : Term n) {R : Slot 2 → Formula (n+1)} (h : Law R) :
    Law (fun S => Slot.registered (D S) a (R S)) := by
  dsimp only [Slot.registered,Session.policy,device]
  derive_shared

def trial (hr : Head r) (p labels : Term n)
    (src : Inaccessible.Deduction.Permanent.Merge.Reserve.History.Row n) :
    Law (fun S => Slot.trialReady (D S) p labels src) := by
  dsimp only [Slot.trialReady,device]
  derive_shared

def called (ht : Head t) (a : Term n) : Law (fun S => (D S).called a) := by
  dsimp only [Session.called,device]
  derive_shared

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared.Visible
