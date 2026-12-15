import TimeTravelZF.Ceilings
import TimeTravelZF.Saturate

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program.Diagram
open Coding Game Stopping Dots

/-- With no base, every old slot points to the new roof. With a base,
only the base points to the new slot and its ceilings are above it. -/
def newEdges (b : Board) (base : Option Nat) : Edges :=
  let i := b.dots.length
  match base with
  | none => (List.range i).map (·, i)
  | some x => (x, i) :: (b.ceilings x).map (i, ·)

def intoSlot := Lists.transform (pairCode.apply₂ (.proj 0) (.proj 1))
def fromSlot := Lists.transform (pairCode.apply₂ (.proj 1) (.proj 0))

theorem eval_intoSlot (xs : List Nat) (i : Nat) :
    intoSlot.eval (two (listCode id xs) i) = edges (xs.map (·, i)) :=
  Lists.eval_transform (pairCode.apply₂ (.proj 0) (.proj 1)) id edgeCode (·, i) i (fun j => eval_pairCode j i) xs

theorem eval_fromSlot (xs : List Nat) (i : Nat) :
    fromSlot.eval (two (listCode id xs) i) = edges (xs.map (i, ·)) :=
  Lists.eval_transform (pairCode.apply₂ (.proj 1) (.proj 0)) id edgeCode (i, ·) i (fun j => eval_pairCode i j) xs

private def chooseEdges (ce : Program 3) : Program 3 :=
  let i := Lists.size.apply₁ (Program.proj (n := 3) 0)
  let x := pred.apply₁ (Program.proj (n := 3) 2)
  ifZero.apply₃ (.proj 2) (intoSlot.apply₂ (Lists.indices.apply₁ i) i)
    (nodeCode.apply₂ (pairCode.apply₂ x i)
      (fromSlot.apply₂ (ce.apply₃ (.proj 0) (.proj 1) x) i))

private theorem eval_chooseEdges (ce : Program 3) (ds : List Dot) (d t : Nat) :
    (chooseEdges ce).eval (three (listCode Dot.code ds) d t) =
      if t = 0 then edges ((List.range ds.length).map (·, ds.length))
      else node (pair (t-1) ds.length)
        (fromSlot.eval (two (ce.eval (three (listCode Dot.code ds) d (t-1))) ds.length)) := by
  simp only [chooseEdges, app₃, app₂, app₁, project, first₃, second₃, last₃,
    eval_pred, Lists.eval_size, Lists.eval_indices, eval_intoSlot, eval_pairCode,
    eval_nodeCode, eval_ifZero]

def birthEdges := chooseEdges ceilings

theorem eval_birthEdges (b : Board) (base : Option Nat) :
    birthEdges.eval (three (listCode Dot.code b.dots) (edges b.graph.down)
      (optionNatCode base)) = edges (newEdges b base) := by
  rw [birthEdges, eval_chooseEdges]
  cases base with
  | none => rw [show optionNatCode none = 0 from rfl, ite_eq_left rfl]; rfl
  | some x =>
    rw [show optionNatCode (some x) = x + 1 from rfl, ite_eq_right (Nat.succ_ne_zero x),
      Nat.add_sub_cancel, eval_ceilings, eval_fromSlot]
    rfl

private def update (sat inc : Program 3) : Program 3 :=
  let down := rightCode.apply₁ (Program.proj (n := 3) 1)
  sat.apply₃ (succ.apply₁ (Lists.size.apply₁ (.proj 0))) (leftCode.apply₁ (.proj 1))
    (Lists.append.apply₂ down (inc.apply₃ (.proj 0) down (.proj 2)))

private theorem eval_update (sat inc : Program 3) (b : Board) (t : Nat) :
    (update sat inc).eval (three (listCode Dot.code b.dots) (graphCode b.graph) t) =
      sat.eval (three (b.dots.length + 1) (edges b.graph.same)
        (Lists.append.eval (two (edges b.graph.down)
          (inc.eval (three (listCode Dot.code b.dots) (edges b.graph.down) t))))) := by
  simp only [update, graphCode, app₃, app₂, app₁, project, first₃, second₃, last₃,
    eval_leftCode, eval_rightCode, unpair_pair, Lists.eval_size]
  rfl

def birthGraph := update saturate birthEdges

theorem eval_birthGraph (s : State) (N : Nat) (base : Option Nat) :
    birthGraph.eval (three (listCode Dot.code s.now.dots) (graphCode s.now.graph)
      (optionNatCode base)) = graphCode (s.birth N base).now.graph := by
  rw [birthGraph, eval_update, eval_birthEdges, Lists.eval_append edgeCode s.now.graph.down (newEdges s.now base),
    eval_saturate]
  rfl

end TimeTravelZF.Arithmetic.Program.Diagram
