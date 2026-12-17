import TimeTravelZF.CounterMember

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}

namespace Strict
open Template
open Numerals (moveContext moveScript)
variable {m : Nat} {i j h r : Term n}

open Extension
namespace Cycle

def sides (t i j : Nat) := ((Pattern.eq t i).neg.conj (Pattern.eq t j).neg).neg
def spec (t p i j : Nat) :=
  (implies (.mem t p) (sides t i j)).conj (implies (sides t i j) (.mem t p))
def pair (p i j : Nat) := every (spec 0 (p+1) (i+1) (j+1))
def separated (t p : Nat) :=
  ((Pattern.mem 0 (p+1)).conj (Pattern.mem 0 (t+1))).ex.neg
def minimal (p : Nat) := ((Pattern.mem 0 (p+1)).conj (separated 0 (p+1))).ex
def regular (p : Nat) := implies (Pattern.mem 0 (p+1)).ex (minimal p)
def cycle := ((Pattern.mem 1 0).conj (.mem 0 1)).ex.ex

def endpoint (u : Nat) (which : u = 1 ∨ u = 2) :
    Derives 3 [(Pattern.mem u 0).neg, pair 0 2 1] := by
  refine .instanceAt (spec 0 1 3 2).neg u (by omega) (.tail _ (.head _)) ?_
  refine .doubleNeg (spec u 0 2 1) (.head _) ?_
  refine .unpack (implies (.mem u 0) (sides u 2 1)) (implies (sides u 2 1) (.mem u 0)) (.head _) ?_
  refine .split (sides u 2 1) (Pattern.mem u 0).neg (.tail _ (.head _)) ?_ ?_
  · refine .doubleNeg ((Pattern.eq u 2).neg.conj (Pattern.eq u 1).neg) (.head _) ?_
    refine .unpack (Pattern.eq u 2).neg (Pattern.eq u 1).neg (.head _) ?_
    by_cases h : u = 1
    · subst u; exact .refl 1 (.tail _ (.head _))
    · have e : u = 2 := which.resolve_left h
      subst u; exact .refl 2 (.head _)
  · exact .clash (Pattern.mem u 0).neg (by simp) (.head _)

def against (u v : Nat) (hu : u < 4) (hv : v < 4) :
    Derives 4 [.eq 0 u,.mem v u,.mem v 1,separated 0 1] := by
  refine .instanceAt ((Pattern.mem 0 2).conj (.mem 0 1)) v hv (by simp [separated]) ?_
  refine .split (.mem v 1) (.mem v 0) (.head _) ?_ ?_
  · exact .clash (.mem v 1) (by simp) (.head _)
  · refine .cut (Pattern.mem v u).neg (by simp only [Pattern.width]; omega) ?_ ?_
    · exact .clash (.mem v u) (by simp) (.head _)
    · exact .replace 0 u (Pattern.mem (v+1) 0).neg (by simp only [Pattern.width]; omega)
        (by simp) (.tail _ (.head _)) (.head _)

def impossible : Derives 4 [.mem 0 1,separated 0 1,.mem 2 1,.mem 3 1,
    .mem 2 3,.mem 3 2,pair 1 3 2] := by
  refine .instanceAt (spec 0 2 4 3).neg 0 (by decide) (by decide) ?_
  refine .doubleNeg (spec 0 1 3 2) (.head _) ?_
  refine .unpack (implies (.mem 0 1) (sides 0 3 2)) (implies (sides 0 3 2) (.mem 0 1)) (.head _) ?_
  refine .split (.mem 0 1) (sides 0 3 2).neg (.head _) ?_ ?_
  · exact .clash (.mem 0 1) (by decide) (.head _)
  · refine .doubleNeg (sides 0 3 2) (.head _) ?_
    refine .split (Pattern.eq 0 3).neg (Pattern.eq 0 2).neg (.head _) ?_ ?_
    · refine .doubleNeg (.eq 0 3) (.head _) ?_
      exact weaken (against 3 2 (by decide) (by decide)) (by decide)
    · refine .doubleNeg (.eq 0 2) (.head _) ?_
      exact weaken (against 2 3 (by decide) (by decide)) (by decide)

def noMinimum : Derives 3 [.mem 1 0,.mem 2 0,.mem 1 2,.mem 2 1,pair 0 2 1] := by
  refine .cut (Pattern.ofZF ZF.regularity) (by decide) ?_ (.ax .regularity trivial (.head _))
  refine .instanceAt (regular 0).neg 0 (by decide) (.head _) ?_
  refine .doubleNeg (regular 0) (.head _) ?_
  refine .split (Pattern.mem 0 1).ex (minimal 0).neg (.head _) ?_ ?_
  · refine .instanceAt (.mem 0 1) 1 (by decide) (.head _) ?_
    exact .clash (.mem 1 0) (by decide) (.head _)
  · refine .doubleNeg (minimal 0) (.head _) ?_
    refine .witness ((Pattern.mem 0 1).conj (separated 0 1)) (.head _) ?_
    refine .unpack (.mem 0 1) (separated 0 1) (.head _) ?_
    exact weaken impossible (by decide)

def noPair : Derives 3 [pair 0 2 1,.mem 1 2,.mem 2 1] := by
  refine .cut (.mem 1 0) (by decide) ?_ (weaken (endpoint 1 (by decide)) (by decide))
  refine .cut (.mem 2 0) (by decide) ?_ (weaken (endpoint 2 (by decide)) (by decide))
  exact weaken noMinimum (by decide)

def closed : Derives 0 [cycle] := by
  refine .witness _ (.head _) (.witness _ (.head _) ?_)
  refine .unpack (.mem 1 0) (.mem 0 1) (.head _) ?_
  refine .cut (Pattern.ofZF ZF.pairing) (by decide) ?_ (.ax .pairing trivial (.head _))
  refine .instanceAt (every (pair 0 2 1).ex).neg 1 (by decide) (.head _) ?_
  refine .doubleNeg (every (pair 0 3 1).ex) (.head _) ?_
  refine .instanceAt (pair 0 3 1).ex.neg 0 (by decide) (.head _) ?_
  refine .doubleNeg (pair 0 2 1).ex (.head _) ?_
  refine .witness (pair 0 2 1) (.head _) ?_
  exact weaken noPair (by decide)

def raiseDepth {k m : Nat} {Γ : List Pattern} (h : Derives k Γ) (e : k ≤ m) : Derives m Γ := by
  match h with
  | .clash A a b => exact .clash A a b
  | .refl x a => exact .refl x a
  | .replace x y A sc a b c => exact .replace x y A (by omega) a b c
  | .ax I ok a => exact .ax I ok a
  | .arbitrary s => exact .arbitrary (raiseDepth s (by omega))
  | .unpack A B a s => exact .unpack A B a (raiseDepth s e)
  | .split A B a l r => exact .split A B a (raiseDepth l e) (raiseDepth r e)
  | .witness A a s => exact .witness A a (raiseDepth s (by omega))
  | .instanceAt A x lt a s => exact .instanceAt A x (by omega) a (raiseDepth s e)
  | .doubleNeg A a s => exact .doubleNeg A a (raiseDepth s e)
  | .cut A sc l r => exact .cut A (Nat.le_trans sc e) (raiseDepth l e) (raiseDepth r e)
termination_by structural h

variable {u v : Nat}

def loop (hu : u < m) (hv : v < m) : Derives m [.mem u v,.mem v u] := by
  refine .cut cycle (by exact Nat.le_trans (by decide : cycle.width ≤ 0) (Nat.zero_le _)) ?_ ?_
  · exact weaken (raiseDepth closed (Nat.zero_le m)) (by simp [List.cons_subset])
  · refine .instanceAt ((Pattern.mem 1 0).conj (.mem 0 1)).ex u hu (.head _) ?_
    refine .instanceAt ((Pattern.mem (u+1) 0).conj (.mem 0 (u+1))) v hv (.head _) ?_
    refine .split (.mem u v) (.mem v u) (.head _) ?_ ?_
    · exact .clash (.mem u v) (by simp) (.head _)
    · exact .clash (.mem v u) (by simp) (.head _)

def forward (_hu : u < m) (hv : v < m) : Derives m [.mem u v,.eq u v] := by
  refine .cut (.mem v v) (by simp only [Pattern.width]; omega) ?_ ?_
  · exact weaken (loop hv hv) (by simp [List.cons_subset])
  · exact .replace u v (.mem 0 (v+1)) (by simp only [Pattern.width]; omega)
      (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.head _)

def reverse (_hu : u < m) (hv : v < m) : Derives m [.mem v u,.eq u v] := by
  refine .cut (.mem v v) (by simp only [Pattern.width]; omega) ?_ ?_
  · exact weaken (loop hv hv) (by simp [List.cons_subset])
  · exact .replace u v (.mem (v+1) 0) (by simp only [Pattern.width]; omega)
      (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.head _)

end Cycle
end Strict

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
