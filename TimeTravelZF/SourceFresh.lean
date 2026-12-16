import TimeTravelZF.SourceLogical

/-! An arbitrary object variable is introduced by cutting against bank
existence. The original premise already records the lifted context.
Read it there and use it as the weakening target. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source
open Arithmetic Arithmetic.Program Coding Stopping Lowering

private def buildFresh (push : Program 2 → Program 2 → Program 2)
    (label : Nat → Program 2 → Program 2)
    (put : Nat → Program 2 → Program 2 → Program 2 → Program 2 → Program 2) : Program 2 :=
  let g : Program 2 := .proj 0
  let child : Program 2 := .proj 1
  let z := constNat 2 0
  let bank := label 4 z
  let banksP := label 10 bank
  let lifted := rightCode.apply₁ (rightCode.apply₁ (tagP child))
  let keep := put 1 (label 1 lifted) (push bank (push banksP lifted)) child z
  let left := put 1 (label 6 bank) (push banksP g) keep z
  let right := put 0 (label 21 z) (push (label 8 banksP) g) z z
  put 3 (label 2 banksP) g left right

def freshCell := buildFresh (fun a b => nodeCode.apply₂ a b) fixed cellP

def freshTree (Γ : Ctx) (l : Tree) :=
  Tree.cut banks (.witness (.bank 0) (.keep (Γ.map F.lift) l)) .bankExists

theorem erase_fresh {n m : Nat} {Γ : Ctx} (d : Der (n+1) m (Γ.map F.lift)) :
    (Der.fresh d).erase = freshTree Γ d.erase := rfl

private theorem build_eq (g child : Nat)
    (push : Program 2 → Program 2 → Program 2)
    (label : Nat → Program 2 → Program 2)
    (put : Nat → Program 2 → Program 2 → Program 2 → Program 2 → Program 2)
    (hp : ∀ a b, (push a b).eval (two g child) = node (a.eval (two g child)) (b.eval (two g child)))
    (hl : ∀ k a, (label k a).eval (two g child) = node k (a.eval (two g child)))
    (hc : ∀ k a b c d, (put k a b c d).eval (two g child) =
      cell k (a.eval (two g child)) (b.eval (two g child)) (c.eval (two g child)) (d.eval (two g child))) :
    (buildFresh push label put).eval (two g child) =
    let bank := node 4 0
    let b := node 10 bank
    let lifted := context child
    let keep := cell 1 (node 1 lifted) (node bank (node b lifted)) child 0
    cell 3 (node 2 b) g (cell 1 (node 6 bank) (node b g) keep 0)
      (cell 0 (node 21 0) (node (node 8 b) g) 0 0) := by
  simp only [buildFresh, hp, hl, hc, app₁, project, first₂, last₂,
    eval_constNat, eval_rightCode, eval_tagP, context]

theorem eval_freshCell (Γ : Ctx) (l : Tree) :
    freshCell.eval (two (listCode formulaCode Γ) (address l (Γ.map F.lift))) =
      address (freshTree Γ l) Γ := by
  unfold freshCell
  rw [build_eq _ _ _ _ _ (by intros; rw [app₂, eval_nodeCode])
    (by intros; rw [fixed, app₂, eval_constNat, eval_nodeCode])
    (fun k a b c d => eval_cellP k a b c d _), context_address]
  have bankLift : banks.lift = banks := rfl
  simp only [freshTree, address, instruction, List.map_cons, bankLift, listCode_cons]
  rfl

end TimeTravelZF.Aux.Replay.Numeric.Source
