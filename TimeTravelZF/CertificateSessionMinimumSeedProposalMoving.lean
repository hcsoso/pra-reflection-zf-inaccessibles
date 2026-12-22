import TimeTravelZF.CertificateSessionMinimumSeedProposalStack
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
local notation "D" => device k r s t q u v c

namespace Moving
variable {x : Slot 2 → Term n}
def registeredAt (hr : Head r) (hs : Head s) (hq : Head q)
    (hu : Head u) (hv : Head v) (hc : Head c) (a : Item x) (y j : Term n) :
    Law (fun S => (D S).registeredAt (x S) y j) := by
  dsimp only [Session.registeredAt,Session.branchSpec,Session.qAt,Session.policy,device]
  derive_shared

def missing (hr : Head r) (hq : Head q) (hu : Head u) (hv : Head v)
    (a : Item x) (j : Term n) : Law (fun S => (D S).missed (x S) j) := by
  dsimp only [Session.missed,Session.policy,device]
  derive_shared

private def registeredAux (hr : Head r) (hq : Head q) (hu : Head u) (hv : Head v)
    (a : Item x) {R : Slot 2 → Formula (n+1)} (h : Law R) :
    Item (fun S => (x S).rename Fin.succ) → Law (fun S => Slot.registered (D S) (x S) (R S)) := by
  dsimp only [Slot.registered,Session.policy,device]
  intro hx
  derive_shared

open Inaccessible.Deduction.Permanent.Merge.Reserve
variable (h : Parts r s t q u v c)
def here (a : Item x) (y j : Term n) : Law (fun S => (D S).active (x S) y j) :=
  activeState k h.fuel h.site h.init h.send h.reply h.scan a (expression y) (expression j)

def idle (a : Item x) (y j : Term n) : Law (fun S => Final.lateIdle (D S) (x S) y j) :=
  universal (impLaw (fixedLaw _) (neg (here k h (lifted a) (rise y) (.var 0))))

def quiet (a : Item x) (y : Term n) : Law (fun S => Final.none (D S) (x S) y) :=
  universal (neg (conjLaw (here k h (lifted a) (rise y) (.var 0))
    (neg (called k (r := r) (s := s) (t := t) (q := q) (u := u) (v := v) (c := c) h.test (.var 0)))))

def occurrences (a : Item x) (y : Term n) : Law (fun S => Slot.occurrences (D S) (x S) y) :=
  registeredAux k (r := r) (s := s) (t := t) (q := q) (u := u) (v := v) (c := c) h.fuel h.init h.send h.reply a
    (registeredAt k (r := r) (s := s) (t := t) (q := q) (u := u) (v := v) (c := c) h.fuel h.site h.init h.send h.reply h.scan (lifted a) (rise y) (.var 0)) (lifted a)

def seed (p labels : Term n) (a : Item x) (y : Term n) (src : History.Row n) :
    Law (fun S => Slot.seedGuard (D S) (Slot.trialReady (D S) p labels src) (x S) y) :=
  conjLaw (conjLaw (ready k h p labels src) (quiet k h a y)) (above .zero (occurrences k h a y))

def start (p labels : Term n) (a : Item x) (y : Term n) (src : History.Row n) :
    Rows (fun S => Slot.seedStalled (D S)
      (Slot.seedGuard (D S) (Slot.trialReady (D S) p labels src) (x S) y) (x S) y) :=
  push (idle k h (lifted (lifted a)) (rise (rise y)) (.var 0))
    (push (last (occurrences k h (lifted a) (rise y)))
      (push (weak (weak (seed k h p labels a y src)))
        (push (weak (missing k (r := r) (s := s) (t := t) (q := q) (u := u) (v := v) (c := c) h.fuel h.init h.send h.reply (lifted a) (.var 0))) (empty _))))


open Dynamic.Session.PhysicalLaunch
def prepared (hr : Head r) (p pc w t ctx xs cs log shelf : Term n) (src : History.Row n) :
    Item (fun S => Seed.prepared (D S) p src pc w t ctx xs cs log shelf) := by
  dsimp only [Seed.prepared,device]
  derive_shared

def input (p labels base : Term n) (a : Item x) (src : History.Row n) :
    Item (fun S => PhysicalSource.input p labels base (x S) src) := by
  derive_shared

end Moving
end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared.Visible
