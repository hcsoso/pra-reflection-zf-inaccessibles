import TimeTravelZF.AnchorStage

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Anchor
open Script.Scan Grid Birth
variable {s N g h x y t a b c d i j r u v z k m : Term n}

variable {p : Term n}

def drawOut {base len next : Program 3} {ys : Fin 3 → Term n}
    (hx : Proof Δ (.eq (.app base ys) x)) (hk : Proof Δ (.eq (.app len ys) k))
    (hc : Proof Δ (.eq (.app next ys) c)) :
    Proof Δ (.eq (.app (drawOutput base len next) ys) (pair (tape x k) c)) :=
  binaryComp .pairCode _ _ ys (binaryComp .nodeCode _ _ ys
    (binaryComp .nodeCode _ _ ys (numeralEquation ys 0) (binaryComp .pairCode _ _ ys hx hk))
    (numeralEquation ys 0)) hc

def cutEmit (N p g s : Term n) (op : Proof Δ (.eq (.unary opcode c) (.numeral 2))) :
    Proof Δ (.eq (.ternary logicalCode N p (packed g s c))
      (pair (tape (index s g) (.numeral 2)) (.binary cutControl s c))) := by
  let ys := input N p (packed g s c)
  have pack : Proof Δ (.eq (.app (.proj 2) ys) (packed g s c)) := .equation (.proj 2 ys)
  have board := value (firstField (secondField pack))
  have ctl := secondField (secondField pack)
  have eq := (unaryComp opcode _ ys ctl).eqTrans op
  have base := binaryComp retainedBase _ _ ys board (firstField pack)
  have cut := binaryComp cutControl _ _ ys board ctl
  exact Orient.selectYes (Orient.equalYes eq (numeralEquation ys 2))
    (drawOut base (numeralEquation ys 2) cut)

def cutStep (p : Term n) (ok : Proof Δ (valid N g s))
    (room : Proof Δ (Internal.lower (amount s) (.unary .succ .one)))
    (op : Proof Δ (.eq (.unary opcode c) (.numeral 2))) :
    let x := index s g
    let k := Term.numeral (n := n) 2
    let moves := push (action x k) g
    let dst := output N s x k
    Proof Δ (.conj (.eq (.ternary (Numeric.advance logicalCode) N p (packed g s c))
        (packed moves dst (.binary cutControl s c))) (valid N moves dst)) := by
  have base := ready (Proof.conjRight ok) room
  have pos : Proof Δ (nonzeroTerm (.numeral 2)) := .succNotZero .one
  exact .conjIntro (advanceSingle p (cutEmit N p g s op)
    ((Birth.step _ _ _ _).eqTrans (Birth.execute N base pos))) (nextDraw ok base pos)

end TreeScan.Travel.Anchor

end TimeTravelZF.Aux.Replay.Numeric.Internal
