import TimeTravelZF.ReplaceComplete

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Replace
namespace Saved

def Adequate (w : Saved) : Prop :=
  ∀ {i j : Nat}, Scoped i j w.gamma → w.tree.erase.check i j w.gamma = true

def wrapped (w : Saved) (g : Ctx) : Tree := Replay.lower (.keep w.gamma w.tree.erase) g

theorem wrapper {w : Saved} (ok : w.Adequate) {i j : Nat} {g : Ctx}
    (scope : Scoped i j g) (inc : ∀ f ∈ w.gamma, f ∈ g) :
    (w.wrapped g).check i j g = true ∧ Normal (w.wrapped g) g ∧
      Stock.SupportedTree (w.wrapped g) g := by
  have small : Scoped i j w.gamma := fun f h => scope f (inc f h)
  refine ⟨lower_checked ?_ scope, lower_normal _ _, (Stock.lowerCovered _ _ _).2 ?_⟩
  · simp only [Tree.check, Bool.and_eq_true, selectable_iff]
    exact ⟨inc, ok small⟩
  · simpa only [Stock.SupportedTree, Stock.Covered, Stock.collect] using w.covered

end Saved

theorem rawAdequate : rawBook.Adequate := by
  intro i j sc
  have bound : 7 ≤ i := (sc (.mem 1 6) (List.mem_cons_self ..)).1
  exact Tree.moreDepth Source.Family.rawProof.checked bound (Nat.zero_le _)

theorem joinAdequate : joinBook.Adequate := by
  intro i j sc
  have bound : 5 ≤ i := (sc (sameAt 4 0) (List.mem_cons_self ..)).1
  exact Tree.moreDepth Source.Family.joinProof.checked bound (Nat.zero_le _)

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
