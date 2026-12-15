import TimeTravelZF.BirthGraph

/-! A birth saves the entire old board before changing any slot. -/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program
open Coding Game Stopping

private def pushLast : Program 2 :=
  Lists.append.apply₂ (.proj 0) (nodeCode.apply₂ (.proj 1) (constNat 2 0))

private theorem eval_pushLast {α : Type} (f : α → Nat) (xs : List α) (x : α) :
    pushLast.eval (two (listCode f xs) (f x)) = listCode f (xs ++ [x]) := by
  simp only [pushLast, app₂, project, first₂, last₂, eval_nodeCode, eval_constNat]
  exact Lists.eval_append f xs [x]

private def newborn (s : State) (N : Nat) (t : Option Nat) : Dot :=
  ⟨t.isNone, s.archive.length, N, List.range s.now.dots.length⟩

private def extend (g : Program 3) : Program 3 :=
  let a := leftCode.apply₁ (Program.proj (n := 3) 1)
  let b := rightCode.apply₁ (Program.proj (n := 3) 1)
  let ds := leftCode.apply₁ b
  let rest := rightCode.apply₁ b
  let flag := ifZero.apply₃ (Program.proj (n := 3) 2) (constNat 3 1) (constNat 3 0)
  let dot := pairCode.apply₂ flag (pairCode.apply₂ (Lists.size.apply₁ a)
    (pairCode.apply₂ (.proj 0) (Lists.indices.apply₁ (Lists.size.apply₁ ds))))
  let graph := g.apply₃ ds (leftCode.apply₁ rest) (.proj 2)
  pairCode.apply₂ (pushLast.apply₂ a b) (pairCode.apply₂ (pushLast.apply₂ ds dot)
    (pairCode.apply₂ graph (rightCode.apply₁ rest)))

private theorem eval_extend (g : Program 3) (s : State) (N : Nat) (t : Option Nat) :
    (extend g).eval (three N s.code (optionNatCode t)) =
      pair (listCode Board.code (s.archive ++ [s.now]))
        (pair (listCode Dot.code (s.now.dots ++ [newborn s N t]))
          (pair (g.eval (three (listCode Dot.code s.now.dots)
              (graphCode s.now.graph) (optionNatCode t)))
            (pair s.now.budget (optionNatCode s.now.pointer)))) := by
  have flag : (if optionNatCode t = 0 then 1 else 0) = boolCode t.isNone := by
    cases t with
    | none => rfl
    | some x => simp [optionNatCode, boolCode]
  rw [← eval_pushLast Board.code s.archive s.now,
    ← eval_pushLast Dot.code s.now.dots (newborn s N t)]
  simp only [extend, app₃, app₂, app₁, project, first₃, second₃, last₃, State.code,
    Board.code, eval_leftCode, eval_rightCode, unpair_pair, eval_constNat,
    eval_ifZero, flag, Lists.eval_size, Lists.eval_indices, eval_pairCode]
  rfl

/-- Budget, state, optional base. -/
def birth := extend Diagram.birthGraph

theorem eval_birth (s : State) (N : Nat) (t : Option Nat) :
    birth.eval (three N s.code (optionNatCode t)) = (s.birth N t).code := by
  rw [birth, eval_extend, Diagram.eval_birthGraph s N t]
  rfl

end TimeTravelZF.Arithmetic.Program
