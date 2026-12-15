import TimeTravelZF.EdgeSelect

/-! Histories record individuals in slot order. Only indices present
in both histories contribute edges, even on non-reachable boards. -/
set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program.Lists
open Coding Stopping

private def item (xs : List Nat) (i : Nat) :=
  optionNatCode (xs[i]?.map id) - 1

private theorem paired (xs ys : List Nat) :
    (List.range (min xs.length ys.length)).map (fun i => (item xs i, item ys i)) =
      xs.zip ys := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h : i < min xs.length ys.length := by simpa using hi
    have hx : i < xs.length := by omega
    have hy : i < ys.length := by omega
    simp [List.getElem_zip, item, List.getElem?_eq_getElem hx,
      List.getElem?_eq_getElem hy, optionNatCode]

private def atIndex : Program 2 :=
  let atSlot := fun (p : Program 1) =>
    pred.apply₁ (lookup.apply₂ (p.apply₁ (Program.proj (n := 2) 1)) (.proj 0))
  pairCode.apply₂ (atSlot leftCode) (atSlot rightCode)

private theorem eval_atIndex (xs ys : List Nat) (i : Nat) :
    atIndex.eval (two i (pair (listCode id xs) (listCode id ys))) =
      edgeCode (item xs i, item ys i) := by
  simp only [atIndex, app₁, app₂, project, first₂, last₂, eval_leftCode, eval_rightCode,
    unpair_pair, eval_lookup, eval_pred, eval_pairCode, edgeCode, item]

def zipEdges : Program 2 :=
  let x := size.apply₁ (Program.proj (n := 2) 0)
  let y := size.apply₁ (Program.proj (n := 2) 1)
  (transform atIndex).apply₂ (indices.apply₁ (ifLt x y x y))
    (pairCode.apply₂ (.proj 0) (.proj 1))

theorem eval_zipEdges (xs ys : List Nat) :
    zipEdges.eval (two (listCode id xs) (listCode id ys)) = listCode edgeCode (xs.zip ys) := by
  have h : (if xs.length < ys.length then xs.length else ys.length) =
      min xs.length ys.length := by split <;> omega
  simp only [zipEdges, app₁, app₂, project, first₂, last₂, eval_size, eval_ifLt, h,
    eval_indices, eval_pairCode]
  rw [eval_transform atIndex id edgeCode (fun i => (item xs i, item ys i)) _
    (eval_atIndex xs ys), paired]

end TimeTravelZF.Arithmetic.Program.Lists
