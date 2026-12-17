import TimeTravelZF.CounterExtension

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
namespace Extension
variable {m i j u v : Nat} {Γ : List Pattern}

def empty (i : Nat) := every (Pattern.mem 0 (i+1)).neg

def emptyClash (mem : Pattern.mem 0 i ∈ Γ) (z : empty i ∈ Γ) : Derives (m+1) Γ := by
  refine .instanceAt (Pattern.mem 0 (i+1)).neg.neg 0 (by omega) z ?_
  refine .doubleNeg (Pattern.mem 0 i).neg (.head _) ?_
  exact .clash (.mem 0 i) (.tail _ (.tail _ mem)) (.head _)

def zeroUnique (hi : i < m) (hj : j < m) :
    Derives m [(Pattern.eq i j).neg, empty i, empty j] :=
  ext hi hj (.head _)
    (emptyClash (.head _) (.tail _ (.tail _ (.tail _ (.head _)))))
    (emptyClash (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def either (u : Nat) := ((Pattern.mem 0 u).neg.conj (Pattern.eq 0 u).neg).neg
def law (u i : Nat) := (implies (.mem 0 i) (either u)).conj (implies (either u) (.mem 0 i))
def successor (u i : Nat) := every (law (u+1) (i+1))

def transport (yes : Pattern.mem 0 i ∈ Γ) (no : (Pattern.mem 0 j).neg ∈ Γ)
    (a : successor u i ∈ Γ) (b : successor u j ∈ Γ) : Derives (m+1) Γ := by
  refine .instanceAt (law (u+1) (i+1)).neg 0 (by omega) a ?_
  refine .doubleNeg (law u i) (.head _) ?_
  refine .unpack (implies (.mem 0 i) (either u)) (implies (either u) (.mem 0 i)) (.head _) ?_
  refine .split (.mem 0 i) (either u).neg (.head _) ?_ ?_
  · exact .clash (.mem 0 i) (by simp only [List.mem_cons, yes, or_true]) (.head _)
  · refine .doubleNeg (either u) (.head _) ?_
    refine .instanceAt (law (u+1) (j+1)).neg 0 (by omega)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ b)))))) ?_
    refine .doubleNeg (law u j) (.head _) ?_
    refine .unpack (implies (.mem 0 j) (either u)) (implies (either u) (.mem 0 j)) (.head _) ?_
    refine .split (either u) (Pattern.mem 0 j).neg (.tail _ (.head _)) ?_ ?_
    · exact .clash (either u) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    · exact .clash (Pattern.mem 0 j).neg (by simp only [List.mem_cons, no, or_true]) (.head _)

def sameSuccessor (hi : i < m) (hj : j < m) (u : Nat) :
    Derives m [(Pattern.eq i j).neg, successor u i, successor u j] :=
  ext hi hj (.head _)
    (transport (u := u+1) (.head _) (.tail _ (.head _))
      (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (transport (u := u+1) (.head _) (.tail _ (.head _))
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.head _)))))

theorem succWidth (u i : Nat) : (successor u i).width = max (u+1) (i+1) := by
  simp only [successor,every,law,implies,either,Pattern.width]
  omega

def nextUnique (hi : i < m) (hj : j < m) (hv : v < m) (u : Nat) :
    Derives m [(Pattern.eq i j).neg, successor u i, successor v j, .eq u v] := by
  refine .cut (successor v i) (by rw [succWidth]; omega) ?_ ?_
  · refine weaken (sameSuccessor hi hj v) ?_
    simp [List.cons_subset]
  · refine .replace u v (successor 0 (i+1)) (by rw [succWidth]; omega)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (.head _)

end Extension

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
