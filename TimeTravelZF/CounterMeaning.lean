import TimeTravelZF.CounterGraph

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


def resultAt (p : Term n) := fun _ : Nat => p
def output := Pattern.value 0 0

/-- Both directions are statements about arbitrary candidate outputs.
No choice of a canonical set representative occurs in the interface. -/
structure Meaning (xs : List (Term n)) (A : Pattern) (p : Term n) where
  width : A.width ≤ xs.length+2
  sound : Task xs (resultAt p) [failure A output]
  complete : Task xs (resultAt p) [failure output A]

def replaceOne {σ : Rename.Slots n} (sub : Task xs ρ [A])
    (e : ∀ {Δ : List (Formula n)}, Proof Δ (.eq (Pattern.code ρ Term.numeral A)
      (Pattern.code σ Term.numeral B))) : Task xs σ [B] where
  program := sub.program
  cost := sub.cost
  run b env s := sub.run b env (.cons (memTransport (.refl _) e (s.get (.head _))) .nil)

def identity (A : Pattern) : Derives m [failure A A] := by
  refine .witness _ (.head _) ?_
  refine .unpack A A.neg (.head _) ?_
  exact .clash A (.head _) (.tail _ (.head _))

def failEq {X Y U V : Term n} (e : Proof Δ (.eq X U)) (h : Proof Δ (.eq Y V)) :
    Proof Δ (.eq (existsCode (sourceJoin X (negCode Y))) (existsCode (sourceJoin U (negCode V)))) :=
  mapTwo .nodeCode (.refl _) (Numerals.joinEq e (mapTwo .nodeCode (.refl _) h))

def zero (xs : List (Term n)) : Meaning xs (empty 0) .zero where
  width := by simp only [Extension.empty,every,Pattern.width]; omega
  sound := replaceOne (ρ := Term.numeral) (Task.fixed (identity (empty 0)))
    (failEq (.refl _) (Numerals.onZero .zero (.refl .zero)).symmEq)
  complete := replaceOne (ρ := Term.numeral) (Task.fixed (identity (empty 0)))
    (failEq (Numerals.onZero .zero (.refl .zero)).symmEq (.refl _))

def fromVariable (hi : i < m) :
    Derives m [.value 0 i,failure (.eq 0 (i+1)) output] := by
  refine .witness _ (.tail _ (.head _)) ?_
  refine .unpack (.eq 0 (i+1)) output.neg (.head _) ?_
  refine .cut (Pattern.value 0 (i+1)).neg (by simp only [Pattern.width]; omega) ?_ ?_
  · exact .clash (.value 0 (i+1)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
  · exact .replace 0 (i+1) (Pattern.value 0 0).neg (by simp only [Pattern.width]; omega)
      (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.head _)

def toVariable (hi : i < m) :
    Derives m [Conflict.prev.neg,.value 0 i,failure output (.eq 0 (i+1))] := by
  refine .witness _ (.tail _ (.tail _ (.head _))) ?_
  refine .unpack output (Pattern.eq 0 (i+1)).neg (.head _) ?_
  refine Conflict.agree (u := 0) (v := i+1) (by omega) (by omega) (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  exact .clash (.eq 0 (i+1)) (.head _) (.tail _ (.tail _ (.head _)))

def uniqueness (xs : List (Term n)) (p : Term n) :
    Task xs (resultAt p) [Conflict.prev] where
  program := Conflict.script p
  cost := Conflict.total p
  run b env s := Conflict.refute b env.scope (s.get (.head _))

def variableMeaning (h : xs[i]? = some p) : Meaning xs (.eq 0 (i+1)) p := by
  have hi : i < xs.length := by
    apply Classical.byContradiction
    intro hn
    rw [List.getElem?_eq_none (by omega)] at h
    contradiction
  refine ⟨by simp only [Pattern.width]; omega, ?_, ?_⟩
  · exact Task.fromInput (i := 0) h (Task.fixed (fromVariable (by omega)))
  · refine Task.fromInput (i := 0) h ?_
    exact Task.cutAt (A := Conflict.prev)
      (Nat.le_trans (by decide : Conflict.prev.width ≤ 0) (Nat.zero_le _))
      ((uniqueness xs p).weaken (by simp [List.cons_subset]))
      (Task.fixed (toVariable (by omega)))

end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
