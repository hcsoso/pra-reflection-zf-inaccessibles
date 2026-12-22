import TimeTravelZF.CertificateSessionMinimumSeedProposalRegisters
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

open Inaccessible.Deduction.Permanent.Merge.Reserve

variable (k : Nat) {r s t q : Slot 2 → Program 1} {u v c : Slot 2 → Program 3}
structure Parts (r s t q : Slot 2 → Program 1) (u v c : Slot 2 → Program 3) where
  fuel : Head r
  site : Head s
  test : Head t
  init : Head q
  send : Head u
  reply : Head v
  scan : Head c

variable (h : Parts r s t q u v c)
local notation "D" => device k r s t q u v c

def here (a y j : Term n) : Law (fun S => (D S).active a y j) :=
  activeState k h.fuel h.site h.init h.send h.reply h.scan (expression a) (expression y) (expression j)

def idle (a y j : Term n) : Law (fun S => Final.lateIdle (D S) a y j) :=
  universal (impLaw (fixedLaw _) (neg (here k h (rise a) (rise y) (.var 0))))

def quiet (a y : Term n) : Law (fun S => Final.none (D S) a y) :=
  universal (neg (conjLaw (here k h (rise a) (rise y) (.var 0))
    (neg (called k (r := r) (s := s) (t := t) (q := q) (u := u) (v := v) (c := c) h.test (.var 0)))))

def occurrences (a y : Term n) : Law (fun S => Slot.occurrences (D S) a y) :=
  registeredHead k (r := r) (s := s) (t := t) (q := q) (u := u) (v := v) (c := c) h.fuel h.init h.send h.reply a
    (registeredAt k (r := r) (s := s) (t := t) (q := q) (u := u) (v := v) (c := c) h.fuel h.site h.init h.send h.reply h.scan (rise a) (rise y) (.var 0))

def ready (p labels : Term n) (src : History.Row n) : Law (fun S => Slot.trialReady (D S) p labels src) :=
  trial k (r := r) (s := s) (t := t) (q := q) (u := u) (v := v) (c := c) h.fuel p labels src

def seed (p labels x y : Term n) (src : History.Row n) :
    Law (fun S => Slot.seedGuard (D S) (Slot.trialReady (D S) p labels src) x y) :=
  conjLaw (conjLaw (ready k h p labels src) (quiet k h x y)) (above .zero (occurrences k h x y))

def shield (p labels x y : Term n) (src : History.Row n) :
    Law (fun S => Slot.shield (D S) p labels src x y) :=
  conjLaw (ready k h p labels src) (quiet k h x y)

abbrev Rows (L : Slot 2 → List (Formula n)) :=
  Budget (fun S T => ∀ (σ : Slots 2 n) g, S.language.stack σ g (L S) = T.language.stack σ g (L S))

def empty (m : Nat) : Rows (n := m) (fun _ => []) := by
  refine ⟨0,?_⟩
  intro S T _ _ σ g
  simp only [Template.Encoding.stack]
def push {L : Slot 2 → List (Formula n)} (a : Law A) (l : Rows L) :
    Rows (fun S => A S :: L S) := by
  refine (a.pair l).map ?_
  intro S T _ eq σ g
  simp only [Template.Encoding.stack]
  exact congr (congrArg Scan.cons (eq.1 σ)) (eq.2 σ g)

def start (p labels x y : Term n) (src : History.Row n) :
    Rows (fun S => Slot.seedStalled (D S)
      (Slot.seedGuard (D S) (Slot.trialReady (D S) p labels src) x y) x y) :=
  push (idle k h (rise (rise x)) (rise (rise y)) (.var 0))
    (push (last (occurrences k h (rise x) (rise y)))
      (push (weak (weak (seed k h p labels x y src)))
        (push (weak (missing k (r := r) (s := s) (t := t) (q := q) (u := u) (v := v) (c := c) h.fuel h.init h.send h.reply (rise x) (.var 0))) (empty _))))

def returning (p labels x y z : Term n) (src : History.Row n) :
    Rows (fun S => Slot.stalled (D S) (Slot.shield (D S) p labels src x y) x y z) :=
  push (idle k h (rise (rise x)) (rise (rise y)) (.var 0))
    (push (last (occurrences k h (rise x) (rise y)))
      (push (weak (here k h (rise x) (rise y) (rise z)))
        (push (weak (weak (shield k h p labels x y src)))
          (push (weak (missing k (r := r) (s := s) (t := t) (q := q) (u := u) (v := v) (c := c) h.fuel h.init h.send h.reply (rise x) (.var 0))) (empty _)))))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared.Visible
