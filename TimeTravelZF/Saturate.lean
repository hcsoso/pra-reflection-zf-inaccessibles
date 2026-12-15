import TimeTravelZF.EdgeSelect

/-! Numerical saturation in the order of the pinned Dots.Graph implementation.
The bound on the intermediate vertices and the bound on the output grid
are independent in the induction. -/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program.Diagram
open Coding Stopping Dots Game

private def l {m : Nat} (x : Program m) := leftCode.apply₁ x
private def r {m : Nat} (x : Program m) := rightCode.apply₁ x
private def rel (es x y : Program 2) := Lists.member.apply₂ es (pairCode.apply₂ x y)

private def bridge : Program 2 :=
  let i := l (Program.proj (n := 2) 0)
  let j := r (Program.proj (n := 2) 0)
  let k := l (Program.proj (n := 2) 1)
  let es := r (Program.proj (n := 2) 1)
  orP (rel es i j) (andP (rel es i k) (rel es k j))

private theorem eval_bridge (es : Edges) (k i j : Nat) :
    bridge.eval (two (pair i j) (pair k (edges es))) = 1 ↔
      (es.contains (i,j) || (es.contains (i,k) && es.contains (k,j))) = true := by
  simp only [bridge, eval_orP, eval_andP, rel, l, r, app₂, app₁, project, first₂, last₂,
    eval_leftCode, eval_rightCode, unpair_pair, eval_pairCode, member_iff,
    Bool.or_eq_true, Bool.and_eq_true]

private def steps (a : Program 2) : Program 2 :=
  .recNat (r (.proj 0)) (a.apply₂ (l (.proj 2)) (pairCode.apply₂ (.proj 0) (.proj 1)))

private theorem steps_next (a : Program 2) (k p : Nat) :
    (steps a).eval (two (k+1) p) =
      a.eval (two (unpair p).1 (pair k ((steps a).eval (two k p)))) := by
  change a.eval (two (leftCode.eval (Fin.cases p Fin.elim0))
    (pairCode.eval (two k ((steps a).eval (two k p))))) = _
  rw [eval_leftCode, eval_pairCode]

private theorem eval_steps (n : Nat) (es : Edges) (k : Nat) :
    (steps (select bridge)).eval (two k (pair n (edges es))) =
      edges ((List.range k).foldl (fun s b => Graph.select n fun i j =>
        s.contains (i,j) || (s.contains (i,b) && s.contains (b,j))) es) := by
  induction k with
  | zero =>
    change rightCode.eval (Fin.cases (pair n (edges es)) Fin.elim0) = edges es
    rw [eval_rightCode, unpair_pair]
  | succ k ih =>
    rw [steps_next, ih, unpair_pair, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    exact eval_select _ _ _ _ (eval_bridge _ k)

def closeEdges : Program 2 :=
  (steps (select bridge)).apply₂ (.proj 0) (pairCode.apply₂ (.proj 0) (.proj 1))

theorem eval_closeEdges (n : Nat) (es : Edges) :
    closeEdges.eval (two n (edges es)) = edges (Graph.close n es) := by
  simp only [closeEdges, app₂, project, first₂, last₂, eval_pairCode]
  exact eval_steps n es n

private def glueTest : Program 2 :=
  let i := l (Program.proj (n := 2) 0)
  let j := r (Program.proj (n := 2) 0)
  orP (orP (equalP i j) (rel (.proj 1) i j)) (rel (.proj 1) j i)

private theorem eval_glueTest (es : Edges) (i j : Nat) :
    glueTest.eval (two (pair i j) (edges es)) = 1 ↔
      (i == j || es.contains (i,j) || es.contains (j,i)) = true := by
  simp only [glueTest, eval_orP, eval_equalP, rel, l, r, app₂, app₁, project, first₂, last₂,
    eval_leftCode, eval_rightCode, unpair_pair, eval_pairCode, member_iff,
    Bool.or_eq_true, beq_iff_eq]

private def witness : Program 2 :=
  let ij := l (Program.proj (n := 2) 1)
  let eq := r (Program.proj (n := 2) 1)
  andP (rel eq (l ij) (l (.proj 0))) (rel eq (r (.proj 0)) (r ij))

private theorem eval_witness (eq : Edges) (i j : Nat) (e : Nat × Nat) :
    witness.eval (two (edgeCode e) (pair (pair i j) (edges eq))) = 1 ↔
      (eq.contains (i,e.1) && eq.contains (e.2,j)) = true := by
  simp only [witness, edgeCode, eval_andP, rel, l, r, app₂, app₁, project, first₂, last₂,
    eval_leftCode, eval_rightCode, unpair_pair, eval_pairCode, member_iff, Bool.and_eq_true]

private def arrowTest : Program 2 :=
  (Lists.existsIn witness).apply₂ (r (.proj 1)) (pairCode.apply₂ (.proj 0) (l (.proj 1)))

private theorem eval_arrowTest (eq arrows : Edges) (i j : Nat) :
    arrowTest.eval (two (pair i j) (pair (edges eq) (edges arrows))) = 1 ↔
      (arrows.any fun e => eq.contains (i,e.1) && eq.contains (e.2,j)) = true := by
  simp only [arrowTest, l, r, app₂, app₁, project, first₂, last₂,
    eval_leftCode, eval_rightCode, unpair_pair, eval_pairCode]
  exact Lists.eval_existsIn _ edgeCode _ _ (eval_witness eq i j) arrows

private def assemble (cl seed ar : Program 2) : Program 3 :=
  let eq := cl.apply₂ (Program.proj (n := 3) 0) (seed.apply₂ (.proj 0) (.proj 1))
  pairCode.apply₂ eq (cl.apply₂ (.proj 0)
    (ar.apply₂ (.proj 0) (pairCode.apply₂ eq (.proj 2))))

private theorem eval_assemble (cl seed ar : Program 2) (n g a : Nat) :
    (assemble cl seed ar).eval (three n g a) =
      let eq := cl.eval (two n (seed.eval (two n g)))
      pair eq (cl.eval (two n (ar.eval (two n (pair eq a))))) := by
  simp only [assemble, app₂, project, first₃, second₃, last₃, eval_pairCode]

/-- First close the symmetric reflexive glue, then transport each genuine
arrow along this relation before taking the second closure. -/
def saturate : Program 3 := assemble closeEdges (select glueTest) (select arrowTest)

theorem eval_saturate (n : Nat) (glue arrows : Edges) :
    saturate.eval (three n (edges glue) (edges arrows)) =
      graphCode (Graph.saturate n glue arrows) := by
  rw [saturate, eval_assemble, eval_select _ _ _ _ (eval_glueTest glue), eval_closeEdges]
  dsimp only
  rw [eval_select _ _ _ _ (eval_arrowTest _ arrows), eval_closeEdges]
  rfl

end TimeTravelZF.Arithmetic.Program.Diagram
