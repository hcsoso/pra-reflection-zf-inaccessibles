import TimeTravelZF.InaccessibleLevel
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}

def autoTest (n : Nat) : Program 2 :=
  let i := leftCode.apply₁ (.proj 0 : Program 2)
  let j := rightCode.apply₁ (.proj 0 : Program 2)
  let a := (level n).apply₂ (.proj 1) i
  let b := (level n).apply₂ (.proj 1) j
  let bound := constNat 2 n
  orP (ltP a b) (andP (ltP i bound) (andP (leP bound j) (equalP a b)))

theorem autoTestOK (n : Nat) (b : Board) (i j : Nat) :
    (autoTest n).eval (two (pair i j) b.code) = 1 ↔
      decide (b.level n i < b.level n j ∨
        (i < n ∧ n ≤ j ∧ b.level n i = b.level n j)) = true := by
  simp only [autoTest,eval_orP,eval_andP,eval_equalP,ltOK,leOK,app₂,app₁,project,
    first₂,last₂,eval_leftCode,eval_rightCode,unpair_pair,eval_constNat,levelOK,decide_eq_true_eq]

def automatic (n : Nat) := (Diagram.select (autoTest n)).apply₂ (width n) (.proj 0)

theorem autoOK (n : Nat) (b : Board) :
    (automatic n).eval (Fin.cases b.code Fin.elim0) = Diagram.edges (b.automatic n) := by
  rw [automatic,app₂,project,Fin.cases_zero,widthOK]
  exact Diagram.eval_select _ _ _ _ (autoTestOK n b)

def closeGraph (n : Nat) : Program 3 :=
  let b : Program 3 := .proj 0
  let arrows := Lists.append.apply₂ (.proj 2) ((automatic n).apply₁ b)
  Diagram.saturate.apply₃ ((width n).apply₁ b) (.proj 1) arrows

theorem closeGraphOK (n : Nat) (b : Board) (g a : Dots.Edges) :
    (closeGraph n).eval (three b.code (Diagram.edges g) (Diagram.edges a)) =
      Game.graphCode (b.close n g a).graph := by
  simp only [closeGraph,app₃,app₂,app₁,project,first₃,second₃,last₃,widthOK,autoOK,
    Diagram.edges,Lists.eval_append]
  exact Diagram.eval_saturate _ _ _

def replaceGraph : Program 2 :=
  pairCode.apply₂ (leftCode.apply₁ (.proj 0))
    (pairCode.apply₂ (.proj 1) (rightCode.apply₁ (rightCode.apply₁ (.proj 0))))

theorem replaceOK (b : Board) (g : Dots.Graph) :
    replaceGraph.eval (two b.code (Game.graphCode g)) = ({b with graph := g} : Board).code := by
  simp only [replaceGraph,app₂,app₁,project,first₂,last₂,Board.code,eval_leftCode,
    eval_rightCode,unpair_pair,eval_pairCode]

def closeBoard (n : Nat) : Program 3 := replaceGraph.apply₂ (.proj 0) (closeGraph n)

theorem closeOK (n : Nat) (b : Board) (g a : Dots.Edges) :
    (closeBoard n).eval (three b.code (Diagram.edges g) (Diagram.edges a)) =
      (b.close n g a).code := by
  rw [closeBoard,app₂,project,first₃,closeGraphOK,replaceOK]
  rfl

end Machine
end TimeTravelZF.Inaccessible
