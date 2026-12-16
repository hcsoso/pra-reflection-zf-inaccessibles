import TimeTravelZF.InstructionCode
import TimeTravelZF.LowerLogic

/-! Local lowering of an addressed instruction. In an instantiation the
premise context already begins with the negated instance. Its payload
supplies the cut formula, with either kind of binder. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Lowering
open Arithmetic Arithmetic.Program Coding Stopping

def tag (x : Nat) := (unpair (x-1)).1
def body (x : Nat) := (unpair (x-1)).2
theorem tag_node (x y : Nat) : tag (node x y) = x := by
  change (unpair (pair x y)).1 = x
  rw [unpair_pair]
theorem body_node (x y : Nat) : body (node x y) = y := by
  change (unpair (pair x y)).2 = y
  rw [unpair_pair]

def context (i : Nat) := (unpair (unpair (tag i)).2).2

theorem context_address (t : Tree) (Γ : Ctx) :
    context (address t Γ) = listCode formulaCode Γ := by
  cases t <;> simp only [address, context, cell, tag_node, unpair_pair]

def clashAt (a g : Nat) := cell 0 (node 0 a) g 0 0
def cutAt (a g l r : Nat) := cell 3 (node 2 a) g l r

def splitAt (op g l r : Nat) :=
  let a := (unpair (body op)).1
  let b := (unpair (body op)).2
  let ga := node a g
  let both := node b ga
  let nb := node 8 b
  let terminal := cell 2 op both (clashAt a (node (node 8 a) both)) (clashAt b (node nb both))
  let right := cell 1 (node 1 (node nb g)) (node nb ga) r 0
  cutAt a g (cutAt b ga terminal right) l

def instanceAtCode (op g l : Nat) :=
  let a := body (tag (context l))
  let ga := node a g
  cutAt a g (cell 1 op ga (clashAt a (node (node 8 a) ga)) 0) l

def unaryAt (op g l : Nat) :=
  let keep := cell 1 op g l 0
  let a := body op
  let neg := node 8 a
  let inst := instanceAtCode op g l
  if tag op < 5 then keep
  else if tag op < 6 then cutAt a g l (clashAt neg (node neg g))
  else if tag op < 7 then keep
  else if tag op < 8 then inst
  else if tag op < 9 then keep else inst

def rebuild (shape op g l r : Nat) :=
  if shape < 1 then cell 0 op g 0 0
  else if shape < 2 then unaryAt op g l
  else if shape < 3 then splitAt op g l r
  else cell 3 op g l r

variable {m : Nat}
def tagP (x : Program m) := leftCode.apply₁ (pred.apply₁ x)
def bodyP (x : Program m) := rightCode.apply₁ (pred.apply₁ x)
def cellP (shape : Nat) (op g l r : Program m) :=
  nodeCode.apply₂ (pairCode.apply₂ (constNat m shape) (pairCode.apply₂ op g)) (pairCode.apply₂ l r)
def fixed (k : Nat) (x : Program m) := nodeCode.apply₂ (constNat m k) x
def clashP (a g : Program m) := cellP 0 (fixed 0 a) g (constNat m 0) (constNat m 0)
def cutP (a g l r : Program m) := cellP 3 (fixed 2 a) g l r

theorem eval_tagP (x : Program m) (ρ : Fin m → Nat) : (tagP x).eval ρ = tag (x.eval ρ) := by
  simp only [tagP, tag, app₁, eval_pred, eval_leftCode]
theorem eval_bodyP (x : Program m) (ρ : Fin m → Nat) : (bodyP x).eval ρ = body (x.eval ρ) := by
  simp only [bodyP, body, app₁, eval_pred, eval_rightCode]
theorem eval_cellP (k : Nat) (o g l r : Program m) (ρ : Fin m → Nat) :
    (cellP k o g l r).eval ρ = cell k (o.eval ρ) (g.eval ρ) (l.eval ρ) (r.eval ρ) := by
  simp only [cellP, cell, app₂, eval_constNat, eval_pairCode, eval_nodeCode]

def splitP (op g l r : Program m) :=
  let a := leftCode.apply₁ (bodyP op)
  let b := rightCode.apply₁ (bodyP op)
  let ga := nodeCode.apply₂ a g
  let both := nodeCode.apply₂ b ga
  let nb := fixed 8 b
  let terminal := cellP 2 op both (clashP a (nodeCode.apply₂ (fixed 8 a) both))
    (clashP b (nodeCode.apply₂ nb both))
  let right := cellP 1 (fixed 1 (nodeCode.apply₂ nb g)) (nodeCode.apply₂ nb ga) r (constNat m 0)
  cutP a g (cutP b ga terminal right) l

theorem eval_splitP (op g l r : Program m) (ρ : Fin m → Nat) :
    (splitP op g l r).eval ρ = splitAt (op.eval ρ) (g.eval ρ) (l.eval ρ) (r.eval ρ) := by
  simp only [splitP, splitAt, cutP, cutAt, clashP, clashAt, fixed, eval_cellP,
    eval_bodyP, app₂, app₁, eval_leftCode, eval_rightCode, eval_nodeCode, eval_constNat]

def instanceP (op g l : Program m) :=
  let ctx := rightCode.apply₁ (rightCode.apply₁ (tagP l))
  let a := bodyP (tagP ctx)
  let ga := nodeCode.apply₂ a g
  cutP a g (cellP 1 op ga (clashP a (nodeCode.apply₂ (fixed 8 a) ga)) (constNat m 0)) l

theorem eval_instanceP (op g l : Program m) (ρ : Fin m → Nat) :
    (instanceP op g l).eval ρ = instanceAtCode (op.eval ρ) (g.eval ρ) (l.eval ρ) := by
  simp only [instanceP, instanceAtCode, context, cutP, cutAt, clashP, clashAt, fixed,
    eval_cellP, eval_bodyP, eval_tagP, app₂, app₁, eval_rightCode, eval_nodeCode, eval_constNat]

def unaryP (op g l : Program m) :=
  let keep := cellP 1 op g l (constNat m 0)
  let a := bodyP op
  let neg := fixed 8 a
  let inst := instanceP op g l
  let test := fun k => ifLt (tagP op) (constNat m k)
  test 5 keep (test 6 (cutP a g l (clashP neg (nodeCode.apply₂ neg g)))
    (test 7 keep (test 8 inst (test 9 keep inst))))

theorem eval_unaryP (op g l : Program m) (ρ : Fin m → Nat) :
    (unaryP op g l).eval ρ = unaryAt (op.eval ρ) (g.eval ρ) (l.eval ρ) := by
  simp only [unaryP, unaryAt, eval_instanceP, eval_ifLt, eval_tagP, cutP, cutAt, clashP,
    clashAt, fixed, eval_cellP, eval_bodyP, app₂, eval_nodeCode, eval_constNat]

def rebuildP (shape op g l r : Program m) :=
  ifLt shape (constNat m 1) (cellP 0 op g (constNat m 0) (constNat m 0))
    (ifLt shape (constNat m 2) (unaryP op g l)
      (ifLt shape (constNat m 3) (splitP op g l r) (cellP 3 op g l r)))

theorem eval_rebuildP (shape op g l r : Program m) (ρ : Fin m → Nat) :
    (rebuildP shape op g l r).eval ρ =
      rebuild (shape.eval ρ) (op.eval ρ) (g.eval ρ) (l.eval ρ) (r.eval ρ) := by
  simp only [rebuildP, rebuild, eval_ifLt, eval_constNat, eval_cellP, eval_unaryP, eval_splitP]

end TimeTravelZF.Aux.Replay.Numeric.Lowering
