import TimeTravelZF.CompanionProgram

/-! Moving the current half of a trip past the restored slots. The credit
cap changes only the credit field. Birth ticks and roof flags stay fixed. -/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program
open Game Coding Stopping Lists

def shiftSlots : Program 2 := transform (add.apply₂ (.proj 1) (.proj 0))

theorem eval_shiftSlots (xs : List Nat) (m : Nat) :
    shiftSlots.eval (two (listCode id xs) m) = listCode id (xs.map (m + ·)) :=
  eval_transform (add.apply₂ (.proj 1) (.proj 0)) id id (m + ·) m
    (by intro x; simp only [app₂, project, first₂, last₂, eval_add, id_eq]) xs

private def shiftEdge : Program 2 :=
  let m : Program 2 := .proj 1
  pairCode.apply₂ (add.apply₂ m (leftCode.apply₁ (.proj 0)))
    (add.apply₂ m (rightCode.apply₁ (.proj 0)))

private theorem eval_shiftEdge (m : Nat) (e : Nat × Nat) :
    shiftEdge.eval (two (edgeCode e) m) = edgeCode (m + e.1, m + e.2) := by
  simp only [shiftEdge, app₂, app₁, project, first₂, last₂, edgeCode, eval_leftCode,
    eval_rightCode, unpair_pair, eval_add, eval_pairCode]

def shiftedEdges : Program 2 := transform shiftEdge

theorem eval_shiftedEdges (es : Dots.Edges) (m : Nat) :
    shiftedEdges.eval (two (listCode edgeCode es) m) = listCode edgeCode (shiftEdges m es) :=
  eval_transform shiftEdge edgeCode edgeCode (fun e ↦ (m + e.1, m + e.2)) m
    (eval_shiftEdge m) es

/-- The parameter pairs the shift with the upper bound on remaining credit. -/
def carryDot : Program 2 :=
  let d : Program 2 := .proj 0
  let p : Program 2 := .proj 1
  let tail := rightCode.apply₁ d
  let info := rightCode.apply₁ tail
  let credit := leftCode.apply₁ info
  let cap := rightCode.apply₁ p
  let history := shiftSlots.apply₂ (rightCode.apply₁ info) (leftCode.apply₁ p)
  pairCode.apply₂ (leftCode.apply₁ d) (pairCode.apply₂ (leftCode.apply₁ tail)
    (pairCode.apply₂ (ifLt credit cap credit cap) history))

theorem eval_carryDot (m cap : Nat) (d : Dot) :
    carryDot.eval (two d.code (pair m cap)) = (d.carry m cap).code := by
  have bound : (if d.credit < cap then d.credit else cap) = min d.credit cap := by
    split <;> omega
  simp only [carryDot, app₂, app₁, project, first₂, last₂, Dot.code, Dot.carry,
    eval_leftCode, eval_rightCode, unpair_pair, eval_ifLt, bound, eval_shiftSlots, eval_pairCode]

def carryDots : Program 2 := transform carryDot

theorem eval_carryDots (m cap : Nat) (ds : List Dot) :
    carryDots.eval (two (listCode Dot.code ds) (pair m cap)) =
      listCode Dot.code (ds.map (Dot.carry m cap)) :=
  eval_transform carryDot Dot.code Dot.code (Dot.carry m cap) (pair m cap)
    (eval_carryDot m cap) ds

/-- The two board codes and the key credit determine the entire new slot list. -/
def pasteDots : Program 3 :=
  let past := leftCode.apply₁ (Program.proj (n := 3) 0)
  let now := leftCode.apply₁ (Program.proj (n := 3) 1)
  let arg := pairCode.apply₂ (size.apply₁ past) (pred.apply₁ (.proj 2))
  Lists.append.apply₂ past (carryDots.apply₂ now arg)

theorem eval_pasteDots (past current : Board) (key mark pivot : Dot) (j z : Nat) :
    pasteDots.eval (three past.code current.code key.credit) =
      listCode Dot.code (paste past current key mark pivot j z).dots := by
  simp only [pasteDots, app₂, app₁, project, first₃, second₃, last₃, Board.code,
    eval_leftCode, unpair_pair, eval_size, eval_pred, eval_pairCode, eval_carryDots,
    eval_append, paste]

end TimeTravelZF.Arithmetic.Program
