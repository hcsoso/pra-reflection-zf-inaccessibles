import TimeTravelZF.ExitArgs

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Exit
open Script.Scan Anchor Lowering
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg : Term n}

def firstMatch : Program 3 :=
  ifOne (equalP (.proj 0) (.proj 2)) (constNat 3 0) (add.apply₂ (.proj 1) (constNat 3 1))

def pos (g a : Term n) := Term.binary findSlot g a
def selected (g xs a b : Term n) := Travel.slot xs (pos g a) b

def posHit (g a : Term n) : Proof Δ (.eq (pos (push a g) a) .zero) := by
  let ys := input a (pos g a) a
  have p : Proof Δ (.eq (.app (.proj 0) ys) a) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 2) ys) a) := .equation (.proj 2 ys)
  exact (foldCons (constNat 1 0) firstMatch a g a).eqTrans
    (Orient.selectYes (Orient.equalYes p q) (numeralEquation ys 0))

def posMiss (g : Term n) (ne : Proof Δ (Formula.eq b a).neg) :
    Proof Δ (.eq (pos (push b g) a) (.unary .succ (pos g a))) := by
  let ys := input b (pos g a) a
  have p : Proof Δ (.eq (.app (.proj 0) ys) b) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 2) ys) a) := .equation (.proj 2 ys)
  have r : Proof Δ (.eq (.app (.proj 1) ys) (pos g a)) := .equation (.proj 1 ys)
  exact (foldCons (constNat 1 0) firstMatch b g a).eqTrans
    (Orient.selectNo (Orient.equalNo p q ne)
      ((binaryComp .add _ _ ys r (oneEq ys)).eqTrans
        ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _)))))

def newest (g xs a b : Term n) : Proof Δ (selected (push a g) (push b xs) a b) :=
  (mapTwo Lists.lookup (.refl _) (posHit g a)).eqTrans (lookupFirst _ _)

def older (t : Term n) (ne : Proof Δ (Formula.eq b a).neg) (h : Proof Δ (selected g xs a d)) :
    Proof Δ (selected (push b g) (push t xs) a d) :=
  (mapTwo Lists.lookup (.refl _) (posMiss g ne)).eqTrans
    ((lookupSame (dropCons _ _ _)).eqTrans h)

def getEq (h : Proof Δ (selected g xs a b)) : Proof Δ (.eq (get g xs a) b) := by
  let ys := input g xs a
  have ctx : Proof Δ (.eq (.app (.proj 0) ys) g) := .equation (.proj 0 ys)
  have data : Proof Δ (.eq (.app (.proj 1) ys) xs) := .equation (.proj 1 ys)
  have key : Proof Δ (.eq (.app (.proj 2) ys) a) := .equation (.proj 2 ys)
  exact (unaryComp .pred _ ys ((binaryComp Lists.lookup _ _ ys data
    (binaryComp findSlot _ _ ys ctx key)).eqTrans h)).eqTrans (predSucc _)

def shadow (g xs a b d : Term n) :
    Proof Δ (.eq (get (push a (push a g)) (push b (push d xs)) a) b) :=
  getEq (newest _ _ _ _)

end TreeScan.Travel.Exit

end TimeTravelZF.Aux.Replay.Numeric.Internal
