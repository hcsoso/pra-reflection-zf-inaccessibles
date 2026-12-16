import TimeTravelZF.WitnessDirection

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Witness
open Script.Scan ZF.Bisimulation Rename Lowering
open Source.Schema (selectP relationP)
open Transfer (atMap)

variable {a b x y d r k : Term n} {s : Program 2} {c j : Nat}

open Source.Family (arg lawP atom rawLeft rawRight forwardCode reverseCode
  reverseOpenCode liftedForward liftedReverse)
variable {xs : Fin 2 → Term n} {p g u v h l : Program 2} {q : Program 3} {m : Nat}

def append : Nat → Program 3 → Program 3
  | 0, extra => extra
  | m+1, extra => eitherP (Keep.rule (m+1)) (append m extra)

def lookup (extra : Program 3) (m : Nat) {i : Nat} (lo : 0 < i) (hi : i ≤ m) :
    Includes (Keep.rule i) (append m extra) := by
  match m with
  | 0 => exact False.elim (by omega)
  | m+1 =>
    by_cases e : i = m+1
    · subst i
      exact .first .here
    · exact .second (lookup extra m lo (by omega))

def checker (extra : Program 3) := Clauses.checker (append 10 extra)
def book (extra : Program 3) (m : Nat) (lo : 0 < m) (hi : m ≤ 10) :
    Includes (Keep.rule m) (checker extra) :=
  Clauses.moreRules (lookup extra 10 lo hi)

def paths (extra : Program 3) : Compare.BinderPaths (checker extra) :=
  Compare.binderPaths (Clauses.books (append 10 extra))

def close (paths : Compare.Paths q) (pos : Proof Δ (Has xs g u))
    (neg : Proof Δ (Has xs g (fixed 8 u))) : Proof Δ (Checked q xs (clashP u g) g) :=
  Orient.clashAt paths.clashes (u := u) (v := g) (.refl _) (.refl _) pos
    (memTransport (.refl _) (fixedEq 8 (.refl _)).symmEq neg)

def cut (paths : Compare.Paths q) (left : Proof Δ (Checked q xs p (Source.Matrix.cons u g)))
    (right : Proof Δ (Checked q xs l (Source.Matrix.cons (fixed 8 u) g))) :
    Proof Δ (Checked q xs (cutP u g p l) g) :=
  Orient.cutAt paths.cuts (u := u) (v := g) (.refl _) (.refl _)
    (transport (.refl _) (listEq xs u g).symmEq left)
    (transport (.refl _) (binaryComp .nodeCode _ g xs (fixedEq 8 (.refl (.app u xs))) (.refl _)).symmEq right)

def transfer (extra : Program 3) {i j : Nat} (ord : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1))
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (eq : Proof Δ (Has xs g (atom (sameAt 1 0)).p))
    (pos : Proof Δ (Has xs g (arg i 4).p)) (neg : Proof Δ (Has xs g (arg j 4).neg.p)) :
    Proof Δ (Checked (checker extra) xs (Source.Schema.transfer i j 4 (.proj 0) g) g) :=
  Transfer.transfer (append 10 extra) ord sc e (.refl (.app g xs))
    (memTransport (.refl _) (Ax.quoteAtom xs 0 (by decide) 1 0).symmEq eq) pos
    (memTransport (.refl _) (fixedEq 8 (.refl _)).symmEq neg)

end TreeScan.Witness

end TimeTravelZF.Aux.Replay.Numeric.Internal
