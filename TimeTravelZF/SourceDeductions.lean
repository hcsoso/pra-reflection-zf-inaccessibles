import TimeTravelZF.CheckedLeaf

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace Stock
open Arithmetic.Stopping Source Source.Quote

def allInputs (es : List Entry) (e : Entry) : Formula 0 :=
  .all (.all (.eq (.unary (checkedLeaf es)
    (.binary (addr e.tree e.ctx) (.var 1) (.var 0))) .one))

def allLeaf (es : List Entry) (valid : Valid es) (e : Entry) (i : Nat)
    (pos : es[i]? = some e) : Proof [] (allInputs es e) :=
  .allIntro (.allIntro (checkedIntro es valid e i pos (.var 1) (.var 0)))

def Deductions (t : Tree) (g : Ctx) : Prop :=
  ∀ e ∈ collect t g, Nonempty (Proof [] (allInputs sourceStock e))

theorem deducible {t : Tree} {g : Ctx} (cov : SupportedTree t g) : Deductions t g := by
  intro e he
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp (cov e he)
  exact ⟨allLeaf sourceStock sourceValid e i pos⟩

open ZF ZF.Bisimulation

theorem sourceDeductions {p : Nat} (ok : refuteZF.eval (Fin.cases p Fin.elim0) = 1) :
    ∃ u : Tree, u.check 0 0 [] = true ∧ Normal u [] ∧
      (compileWith sourceBuilder).eval (Fin.cases p Fin.elim0) = address u [] ∧
      Deductions u [] := by
  obtain ⟨t,ht,cov,h⟩ := compile_covered replace_ok Family.separation_ok replacement_ok ok
  exact ⟨Replay.lower t [],lower_checked ht (by simp [Scoped]),lower_normal _ _,
    normalize_correct h,deducible ((lowerCovered _ _ _).mpr cov)⟩

end Stock
end TimeTravelZF.Aux.Replay.Numeric.Internal
