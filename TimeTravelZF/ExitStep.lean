import TimeTravelZF.ExitDispatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Exit
open Script.Scan Anchor Lowering
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg : Term n}

variable {op : Nat}

def terminal (op : Nat) := op ≠ 2 ∧ op ≠ 1 ∧ op ≠ 3 ∧ op ≠ 6 ∧ op ≠ 8

def terminalCommand (p : Term n) (ret : Return Δ N s y t j a d u v w)
    (args : Proof Δ (.eq (.unary terminalArgs c) (pair (denial y t frame deps) arg))) :
    Proof Δ (.eq (.ternary terminalCode p s c)
      (pair (push (Travel.move y t y t j) .zero) (next p frame deps arg j))) := by
  let ys := input p s c
  have table : Proof Δ (.eq (.app (.proj 0) ys) p) := .equation (.proj 0 ys)
  have state : Proof Δ (.eq (.app (.proj 1) ys) s) := .equation (.proj 1 ys)
  have ctlEq : Proof Δ (.eq (.app (.proj 2) ys) c) := .equation (.proj 2 ys)
  exact (ternaryComp Numeric.invoke _ _ _ ys table state
    ((unaryComp terminalArgs _ ys ctlEq).eqTrans args)).eqTrans (invokeEq p ret _ _ _)

def advanced (N p g s c y t j a d u v frame deps arg : Term n) :=
  let moves := push (Travel.move y t y t j) g
  let dst := result s a d u v j t
  Formula.conj (.eq (.ternary (Numeric.advance logicalCode) N p (Anchor.packed g s c))
      (Anchor.packed moves dst (next p frame deps arg j))) (valid N moves dst)

def run (p : Term n) (ok : Proof Δ (valid N g s)) (which : terminal op)
    (tag : Proof Δ (.eq (.unary opcode c) (.numeral op)))
    (args : Proof Δ (.eq (.unary terminalArgs c) (pair (denial y t frame deps) arg)))
    (ret : Return Δ N s y t j a d u v w) :
    Proof Δ (advanced N p g s c y t j a d u v frame deps arg) := by
  have cmd := (terminalEmit N p g s which tag).eqTrans (terminalCommand p ret args)
  have exec := (tickEq N s y t y t j).eqTrans (Travel.execute ret.guards)
  exact .conjIntro (advanceSingle p cmd exec) (nextTrip ok ret.guards)

end TreeScan.Travel.Exit

end TimeTravelZF.Aux.Replay.Numeric.Internal
