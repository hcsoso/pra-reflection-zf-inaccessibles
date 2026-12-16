import TimeTravelZF.AnchorSelect

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Anchor
open Script.Scan Grid Birth
variable {s N g h x y t a b c d i j r u v z k m : Term n}

variable {l : Nat}

def structuralEmit (N p g s : Term n) (h : l = 1 ∨ l = 3 ∨ l = 6 ∨ l = 8)
    (op : Proof Δ (.eq (.unary opcode c) (.numeral l))) :
    Proof Δ (.eq (.ternary logicalCode N p (packed g s c))
      (pair (tape (index s g) .one) (.unary structuralControl c))) := by
  let ys := input N p (packed g s c)
  have pack : Proof Δ (.eq (.app (.proj 2) ys) (packed g s c)) := .equation (.proj 2 ys)
  have board := value (firstField (secondField pack))
  have ctl := secondField (secondField pack)
  have eq := (unaryComp opcode _ ys ctl).eqTrans op
  have base := binaryComp retainedBase _ _ ys board (firstField pack)
  exact structuralSelect h eq (drawOut base (oneEq ys) (unaryComp structuralControl _ ys ctl))

def structuralStep (p : Term n) (ok : Proof Δ (valid N g s))
    (room : Proof Δ (Internal.lower (amount s) (.unary .succ .one)))
    (h : l = 1 ∨ l = 3 ∨ l = 6 ∨ l = 8)
    (op : Proof Δ (.eq (.unary opcode c) (.numeral l))) :
    let x := index s g
    let moves := push (action x .one) g
    let dst := output N s x .one
    Proof Δ (.conj (.eq (.ternary (Numeric.advance logicalCode) N p (packed g s c))
        (packed moves dst (.unary structuralControl c))) (valid N moves dst)) := by
  have base := ready (Proof.conjRight ok) room
  have pos : Proof Δ (nonzeroTerm .one) := .succNotZero .zero
  exact .conjIntro (advanceSingle p (structuralEmit N p g s h op)
    ((Birth.step _ _ _ _).eqTrans (Birth.execute N base pos))) (nextDraw ok base pos)

def terminalEmit (N p g s : Term n) (h : l ≠ 2 ∧ l ≠ 1 ∧ l ≠ 3 ∧ l ≠ 6 ∧ l ≠ 8)
    (op : Proof Δ (.eq (.unary opcode c) (.numeral l))) :
    Proof Δ (.eq (.ternary logicalCode N p (packed g s c)) (.ternary terminalCode p s c)) := by
  let ys := input N p (packed g s c)
  have pack : Proof Δ (.eq (.app (.proj 2) ys) (packed g s c)) := .equation (.proj 2 ys)
  have board := value (firstField (secondField pack))
  have ctl := secondField (secondField pack)
  have eq := (unaryComp opcode _ ys ctl).eqTrans op
  exact terminalSelect h eq (ternaryComp terminalCode (.proj 1) _ _ ys (.equation (.proj 1 ys))
    board ctl)

end TreeScan.Travel.Anchor

end TimeTravelZF.Aux.Replay.Numeric.Internal
