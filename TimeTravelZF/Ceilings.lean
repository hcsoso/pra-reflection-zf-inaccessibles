import TimeTravelZF.EdgeSelect

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program
open Game Coding Stopping

/-- Input is the optional code returned by lookup. -/
def roofFlag : Program 1 :=
  ifZero.apply₃ (.proj 0) (.zero 1) (leftCode.apply₁ (pred.apply₁ (.proj 0)))

theorem eval_roofFlag (o : Option Dot) :
    roofFlag.eval (Fin.cases (optionNatCode (o.map Dot.code)) Fin.elim0) = 1 ↔
      o.any Dot.roof = true := by
  cases o with
  | none =>
    change roofFlag.eval (Fin.cases 0 Fin.elim0) = 1 ↔ false = true
    simp only [roofFlag, app₃, project, Fin.cases_zero, eval_ifZero, ↓reduceIte]
    exact iff_of_false (by decide) (by decide)
  | some d =>
    change roofFlag.eval (Fin.cases (d.code + 1) Fin.elim0) = 1 ↔ d.roof = true
    simp only [roofFlag, app₃, app₁, project, Fin.cases_zero, eval_ifZero, Nat.succ_ne_zero,
      ↓reduceIte, eval_pred, Nat.add_sub_cancel, eval_leftCode, Dot.code, unpair_pair]
    cases d.roof <;> decide

private def above : Program 2 :=
  let dots := leftCode.apply₁ (Program.proj (n := 2) 1)
  let dx := rightCode.apply₁ (Program.proj (n := 2) 1)
  andP (roofFlag.apply₁ (Lists.lookup.apply₂ dots (.proj 0)))
    (Lists.member.apply₂ (leftCode.apply₁ dx)
      (pairCode.apply₂ (rightCode.apply₁ dx) (.proj 0)))

private theorem eval_above (b : Board) (x i : Nat) :
    above.eval (two i (pair (listCode Dot.code b.dots)
      (pair (listCode edgeCode b.graph.down) x))) = 1 ↔
      (b.isRoof i && b.below x i) = true := by
  simp only [above, eval_andP, app₁, app₂, project, first₂, last₂, eval_leftCode,
    eval_rightCode, unpair_pair, eval_pairCode, Lists.eval_lookup, eval_roofFlag,
    eval_below, Board.isRoof, Bool.and_eq_true]

/-- Read the dot list, strict relation and base slot, in that order. -/
def ceilings : Program 3 :=
  (Lists.selectBy above).apply₂ (Lists.indices.apply₁ (Lists.size.apply₁ (.proj 0)))
    (pairCode.apply₂ (.proj 0) (pairCode.apply₂ (.proj 1) (.proj 2)))

theorem eval_ceilings (b : Board) (x : Nat) :
    ceilings.eval (three (listCode Dot.code b.dots) (listCode edgeCode b.graph.down) x) =
      listCode id (b.ceilings x) := by
  simp only [ceilings, app₁, app₂, project, first₃, second₃, last₃, eval_pairCode,
    Lists.eval_size, Lists.eval_indices]
  exact Lists.eval_selectBy above id _ (fun i => b.isRoof i && b.below x i)
    (eval_above b x) _

end TimeTravelZF.Arithmetic.Program
