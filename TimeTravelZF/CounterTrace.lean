import TimeTravelZF.CounterTermCheck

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

open Template
variable {ρ : Rename.Slots n} {Γ Ω : List Pattern} {A : Pattern}

namespace Graph
open Extension
variable {B : Pattern} {m i j : Nat}


namespace Trace

/-- The weaker trace leaves the graph intact when dropping its last
index. Entries with larger indices no longer need to be removed. -/
def entry (f i v : Nat) := Pattern.ofZF (ZF.Omega.entry f i v)
def index (i y : Nat) := ((Pattern.mem i y).neg.conj (Pattern.eq i y).neg).neg
def unique (f i v : Nat) := every (implies (entry (f+1) (i+1) 0) (.eq 0 (v+1)))
def assigned (f i : Nat) := ((entry (f+1) (i+1) 0).conj (unique (f+1) (i+1) 0)).ex
def functional (f y : Nat) :=
  every (implies (index 0 (y+1)) (assigned (f+1) 0))
def coverage (f y : Nat) :=
  every (implies (.mem 0 (f+1))
    ((index 1 (y+3)).conj (Pattern.ofZF (ZF.Omega.ordered 1 0 2))).ex.ex)

def start (mul : Bool) (x z : Nat) : Pattern := if mul then Extension.empty z else .eq z x
def base (mul : Bool) (x : Nat) :=
  ((Extension.empty 1).conj ((entry 2 1 0).conj (start mul (x+3) 0))).ex.ex
def operation (mul : Bool) (x v u : Nat) : Pattern :=
  if mul then Pattern.ofZF (ZF.Omega.add v x u) else successor v u
def advance (mul : Bool) (x y : Nat) :=
  every (every (implies (.mem 1 (y+3)) (implies (entry 2 1 0)
    (((successor 3 1).conj ((entry 4 1 0).conj (operation mul (x+5) 2 0))).ex.ex))))
def tail (mul : Bool) (x y z : Nat) :=
  (base mul x).conj ((entry 0 (y+1) (z+1)).conj (advance mul x y))
def loose (mul : Bool) (x y z : Nat) :=
  ((functional 0 (y+1)).conj (tail mul x y z)).ex
def exactTrace (mul : Bool) (x y z : Nat) :=
  (((coverage 0 (y+1)).conj (functional 0 (y+1))).conj (tail mul x y z)).ex

theorem coincides (mul : Bool) (x y z : Nat) :
    exactTrace mul x y z =
      Pattern.ofZF (if mul then ZF.Omega.mul x y z else ZF.Omega.add x y z) := by
  cases mul <;> rfl

def allAt {u : Nat} (hu : u < m) (h : every A ∈ Γ)
    (s : Derives m (A.plug u :: Γ)) : Derives m Γ := by
  refine .instanceAt A.neg u hu h ?_
  refine .doubleNeg (A.plug u) (.head _) ?_
  exact weaken s (keep (fun _ e => .tail _ e) _)

def mp (h : implies A B ∈ Γ) (a : A ∈ Γ) (s : Derives m (B :: Γ)) : Derives m Γ := by
  refine .split A B.neg h ?_ ?_
  · exact .clash A (.tail _ a) (.head _)
  · refine .doubleNeg B (.head _) ?_
    exact weaken s (keep (fun _ e => .tail _ e) _)

def forget {C : Pattern} (h : ((A.conj B).conj C).ex ∈ Γ)
    (no : (B.conj C).ex.neg ∈ Γ) : Derives m Γ := by
  refine .witness _ h ?_
  refine .unpack (A.conj B) C (.head _) ?_
  refine .unpack A B (.head _) ?_
  have lit := List.mem_map_of_mem (f := Pattern.lift) no
  refine .instanceAt ((B.conj C).rename (ZF.up Nat.succ)) 0 (by omega)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ lit))))) ?_
  have e : ((B.conj C).rename (ZF.up Nat.succ)).plug 0 = B.conj C := by
    unfold Pattern.plug
    rw [renameTwice]
    have iden : ZF.push 0 id ∘ ZF.up Nat.succ = id := by
      funext i; cases i <;> rfl
    rw [iden,renameSelf]
  rw [e]
  refine .split B C (.head _) ?_ ?_
  · exact .clash B (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
  · exact .clash C (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)

end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
