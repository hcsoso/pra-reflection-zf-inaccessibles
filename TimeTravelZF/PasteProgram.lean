import TimeTravelZF.ZipProgram
import TimeTravelZF.BirthGraph
import TimeTravelZF.CarryProgram

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program.Trip
open Game Coding Stopping Dots Lists

private def lowerTest : Program 2 :=
  Lists.member.apply₂ (leftCode.apply₁ (.proj 1))
    (pairCode.apply₂ (leftCode.apply₁ (.proj 0)) (rightCode.apply₁ (.proj 1)))

private theorem eval_lowerTest (b : Board) (j : Nat) (e : Nat × Nat) :
    lowerTest.eval (two (edgeCode e) (pair (listCode edgeCode b.graph.down) j)) = 1 ↔
      b.below e.1 j = true := by
  simp only [lowerTest, edgeCode, app₂, app₁, project, first₂, last₂, eval_leftCode,
    eval_rightCode, unpair_pair, eval_pairCode, eval_below]

private def shiftSecond : Program 2 :=
  pairCode.apply₂ (leftCode.apply₁ (.proj 0))
    (add.apply₂ (.proj 1) (rightCode.apply₁ (.proj 0)))

private theorem eval_shiftSecond (m : Nat) (es : Edges) :
    (transform shiftSecond).eval (two (listCode edgeCode es) m) =
      listCode edgeCode (es.map fun e => (e.1, m + e.2)) := by
  apply eval_transform
  intro e
  simp only [shiftSecond, edgeCode, app₂, app₁, project, first₂, last₂, eval_leftCode,
    eval_rightCode, unpair_pair, eval_add, eval_pairCode]

def lowerEdges (b : Board) (hist : List Nat) (j : Nat) : Edges :=
  let m := b.dots.length
  (((List.range m).zip hist).filter (fun e => b.below e.1 j)).map fun e => (e.1, m + e.2)

def lower : Program 3 :=
  let b := Program.proj (n := 3) 0
  let m := size.apply₁ (leftCode.apply₁ b)
  let d := rightCode.apply₁ (leftCode.apply₁ (rightCode.apply₁ b))
  let pairs := zipEdges.apply₂ (indices.apply₁ m) (.proj 1)
  (transform shiftSecond).apply₂ ((selectBy lowerTest).apply₂ pairs
    (pairCode.apply₂ d (.proj 2))) m

theorem eval_lower (b : Board) (hist : List Nat) (j : Nat) :
    lower.eval (three b.code (listCode id hist) j) = listCode edgeCode (lowerEdges b hist j) := by
  simp only [lower, app₁, app₂, project, first₃, second₃, last₃, Board.code, graphCode,
    eval_leftCode, eval_rightCode, unpair_pair, eval_size, eval_indices, eval_zipEdges,
    eval_pairCode]
  rw [eval_selectBy lowerTest edgeCode _ (fun e => b.below e.1 j) (eval_lowerTest b j),
    eval_shiftSecond]
  rfl

def payload (key mark pivot : Dot) (j z : Nat) :=
  pair key.code (pair mark.code (pair pivot.code (pair j z)))

private def l (x : Program 3) := leftCode.apply₁ x
private def r (x : Program 3) := rightCode.apply₁ x
private def history (x : Program 3) := r (r (r x))
private def graph (x : Program 3) := l (r x)
private def width (x : Program 3) := size.apply₁ (l x)

private def glue (lo : Program 3) : Program 3 :=
  let m := width (.proj 0)
  let eq := Lists.append.apply₂ (l (graph (.proj 0)))
    (shiftedEdges.apply₂ (l (graph (.proj 1))) m)
  let p := Program.proj (n := 3) 2
  let h := zipEdges.apply₂ (history (l (r (r p)))) (shiftSlots.apply₂ (history (l p)) m)
  let below := lo.apply₃ (.proj 0) (history (l (r p))) (l (r (r (r p))))
  Lists.append.apply₂ (Lists.append.apply₂ eq h) below

def glueEdges (a b : Board) (key mark pivot : Dot) (j : Nat) : Edges :=
  let m := a.dots.length
  a.graph.same ++ shiftEdges m b.graph.same ++ pivot.hist.zip (key.hist.map (m + ·)) ++
    lowerEdges a mark.hist j

private theorem eval_glue (a b : Board) (key mark pivot : Dot) (j z : Nat) :
    (glue lower).eval (three a.code b.code (payload key mark pivot j z)) =
      listCode edgeCode (glueEdges a b key mark pivot j) := by
  have lo := eval_lower a mark.hist j
  unfold Board.code graphCode at lo
  simp only [glue, width, graph, history, l, r, payload, app₃, app₂, app₁, project,
    first₃, second₃, last₃, Dot.code, Board.code, graphCode, eval_leftCode, eval_rightCode,
    unpair_pair, eval_size, eval_shiftSlots, eval_zipEdges, eval_shiftedEdges, lo, eval_append,
    glueEdges]

def arrows : Program 3 :=
  let m := width (.proj 0)
  let z := r (r (r (r (.proj 2))))
  let down := Lists.append.apply₂ (r (graph (.proj 0)))
    (shiftedEdges.apply₂ (r (graph (.proj 1))) m)
  Lists.append.apply₂ down (Diagram.intoSlot.apply₂ (indices.apply₁ m) (add.apply₂ m z))

def arrowEdges (a b : Board) (z : Nat) : Edges :=
  let m := a.dots.length
  a.graph.down ++ shiftEdges m b.graph.down ++ (List.range m).map (·, m + z)

theorem eval_arrows (a b : Board) (key mark pivot : Dot) (j z : Nat) :
    arrows.eval (three a.code b.code (payload key mark pivot j z)) =
      listCode edgeCode (arrowEdges a b z) := by
  simp only [arrows, width, graph, l, r, payload, app₂, app₁, project, first₃, second₃,
    last₃, Board.code, graphCode, eval_leftCode, eval_rightCode, unpair_pair, eval_size,
    eval_shiftedEdges, eval_indices, eval_add, Diagram.eval_intoSlot, eval_append, arrowEdges]

private def assemble (ds sat eq down : Program 3) : Program 3 :=
  let n := add.apply₂ (width (.proj 0)) (width (.proj 1))
  let credit := l (r (r (l (.proj 2))))
  pairCode.apply₂ (ds.apply₃ (.proj 0) (.proj 1) credit)
    (pairCode.apply₂ (sat.apply₃ n eq down) (r (r (.proj 0))))

private theorem eval_assemble (ds sat eq down : Program 3) (a b : Board)
    (key mark pivot : Dot) (j z : Nat) :
    (assemble ds sat eq down).eval (three a.code b.code (payload key mark pivot j z)) =
      let ρ := three a.code b.code (payload key mark pivot j z)
      pair (ds.eval (three a.code b.code key.credit))
        (pair (sat.eval (three (a.dots.length + b.dots.length) (eq.eval ρ) (down.eval ρ)))
          (pair a.budget (optionNatCode a.pointer))) := by
  simp only [assemble, width, l, r, app₃, app₂, app₁, project, first₃, second₃, last₃,
    payload, Dot.code, Board.code, eval_leftCode, eval_rightCode, unpair_pair, eval_size,
    eval_add, eval_pairCode]

def pasteBoard : Program 3 := assemble pasteDots Diagram.saturate (glue lower) arrows

theorem eval_pasteBoard (a b : Board) (key mark pivot : Dot) (j z : Nat) :
    pasteBoard.eval (three a.code b.code (payload key mark pivot j z)) =
      (paste a b key mark pivot j z).code := by
  rw [pasteBoard, eval_assemble]
  dsimp only
  rw [eval_pasteDots a b key mark pivot j z, eval_glue, eval_arrows, Diagram.eval_saturate]
  rfl

end TimeTravelZF.Arithmetic.Program.Trip
