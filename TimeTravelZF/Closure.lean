import TimeTravelZF.Maximality
import TimeTravelZF.NumberTerms

/-!
# Universal closure of arithmetic formulas and proofs

The first free slot becomes the innermost universally bound variable. When there
are no open assumptions, each such binding is a universal introduction in either
proof calculus.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic

namespace PRLogic.Formula

/-- Bind all free variables, beginning at index zero. -/
def close : (k : Nat) → Formula k → Formula 0
  | 0, A => A
  | k + 1, A => close k (.all A)

/-- Universal closure asserts the original formula at every assignment. -/
theorem holds_close (k : Nat) (A : Formula k) :
    (close k A).Holds Fin.elim0 ↔ ∀ ρ : Fin k → Nat, A.Holds ρ := by
  induction k with
  | zero =>
    refine ⟨fun h ρ ↦ ?_, fun h ↦ h Fin.elim0⟩
    have eq : ρ = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    rw [eq]
    exact h
  | succ k ih =>
    rw [close, ih]
    simp only [Holds]
    constructor
    · intro h ρ
      have eq : (Fin.cases (ρ 0) (fun i ↦ ρ i.succ) : Fin (k + 1) → Nat) = ρ := by
        funext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      exact eq ▸ h (fun i ↦ ρ i.succ) (ρ 0)
    · exact fun h ρ x ↦ h (Fin.cases x ρ)

end PRLogic.Formula

open PRLogic

/-- Close an open theorem of PRA by repeated universal introduction. -/
def PRA.Proof.close {k : Nat} {A : Formula k} (p : PRA.Proof [] A) :
    PRA.Proof [] (Formula.close k A) :=
  Nat.rec (motive := fun n ↦ ∀ B : Formula n, PRA.Proof [] B → PRA.Proof [] (Formula.close n B))
    (fun _ proof ↦ proof) (fun _ ih B proof ↦ ih (.all B) (.allIntro proof)) k A p

/-- Close a theorem of PRA with the history maximality scheme. -/
def HistoryInduction.Proof.close {g : HistoryInduction.Language} {k : Nat} {A : Formula k}
    (p : HistoryInduction.Proof g [] A) : HistoryInduction.Proof g [] (Formula.close k A) :=
  Nat.rec (motive := fun n ↦ ∀ B : Formula n, HistoryInduction.Proof g [] B →
      HistoryInduction.Proof g [] (Formula.close n B))
    (fun _ proof ↦ proof) (fun _ ih B proof ↦ ih (.all B) (.allIntro proof)) k A p

end TimeTravelZF.Arithmetic
