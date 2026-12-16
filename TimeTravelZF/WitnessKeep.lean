import TimeTravelZF.WitnessChallenge

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Witness
open Script.Scan ZF.Bisimulation Rename Lowering
open Source.Schema (selectP relationP)
open Transfer (atMap)

variable {a b x y d r k : Term n} {s : Program 2} {c j : Nat}

open Single
variable {xs : Fin 2 → Term n} {p g u v h l : Program 2} {q : Program 3} {m : Nat}

def Sub (xs : Fin 2 → Term n) (g : Program 2) (m : Nat) (h : Program 2) :=
  Keep.included (.app g xs) m (.app h xs)

def done (xs : Fin 2 → Term n) (g : Program 2) :
    Proof Δ (Sub xs g 0 Source.Family.nil.p) := numeralEquation xs 0

def add (head : Proof Δ (Has xs g u)) (tail : Proof Δ (Sub xs g m h)) :
    Proof Δ (Sub xs g (m+1) (Source.Matrix.cons u h)) :=
  Keep.move _ (listEq xs u h).symmEq (Keep.cons (m := m) head tail)

def keep (path : Includes (Keep.rule m) q)
    (sub : Proof Δ (Sub xs g m h)) (ok : Proof Δ (Checked q xs p h)) :
    Proof Δ (Checked q xs (Source.weakenP p g) g) :=
  Keep.weaken path (p := p) (v := g) (.refl _) (.refl _) sub ok

def flip (paths : Compare.Paths q) (path : Includes (Keep.rule m) q)
    (mem : Proof Δ (Has xs g (fixed 8 (fixed 8 u))))
    (sub : Proof Δ (Sub xs (Source.Matrix.cons u g) m (Source.Matrix.cons u g)))
    (prev : Proof Δ (Checked q xs p (Source.Matrix.cons u g))) :
    Proof Δ (Checked q xs (Source.Matrix.flipP u g p) g) := by
  let w := Source.weakenP p (Source.Matrix.cons u g)
  have e := buildCell 1 (fixedEq 5 (Proof.refl (.app u xs))) (Proof.refl (.app g xs))
    (Proof.refl (.app w xs)) (numeralEquation (Δ := Δ) xs 0)
  have yes := memTransport (.refl _) (fixedEq 8 (fixedEq 8 (Proof.refl (.app u xs)))).symmEq mem
  exact transport ((mapOne lowerCode e).eqTrans (lowerNeg _ _ _)) (.refl _)
    (lowerDoubleIntro paths.cuts paths.clashes yes
      (transport (.refl _) (listEq xs u g).symmEq (keep path sub prev)))

/-- An explicit presentation of the context supplies every head in order.
Membership uses the given position even if two heads coincide. -/
inductive Length : Program 2 → Nat → Type where
  | nil : Length Source.Family.nil.p 0
  | more {u g : Program 2} {m : Nat} : Length g m → Length (Source.Matrix.cons u g) (m+1)

def copy {h : Program 2} {m : Nat} (len : Length h m) (incl : ∀ v, Proof Δ (Has xs h v) → Proof Δ (Has xs g v)) :
    Proof Δ (Sub xs g m h) := by
  match len with
  | .nil => exact done xs g
  | @Length.more u t i rest =>
    exact add (incl u (here xs u t)) (copy rest (fun v h => incl v (later u h)))

def self (xs : Fin 2 → Term n) (len : Length g m) : Proof Δ (Sub xs g m g) :=
  copy len (fun _ p => p)

end TreeScan.Witness

end TimeTravelZF.Aux.Replay.Numeric.Internal
