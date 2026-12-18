import TimeTravelZF.BoundaryPermanent
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}


def closedGraph (k : Nat) (b g a : Term n) := Term.ternary (Machine.closeGraph k) b g a
def automatic (k : Nat) (b : Term n) := Term.unary (Machine.automatic k) b
def below (k : Nat) (b g a i j : Term n) :=
  mem (snd (closedGraph k b g a)) (pair i j)

def autoAt (lt : Proof Δ (Internal.lower (level k b j) (.unary .succ (level k b i)))) :
    Proof Δ (passes (Machine.autoTest k) (pair i j) b) := by
  let ys : Fin 2 → Term n := Fin.cases (pair i j) (Fin.cases b Fin.elim0)
  have arg : Proof Δ (.eq (.app (.proj 0) ys) (pair i j)) := .equation (.proj 0 ys)
  have board : Proof Δ (.eq (.app (.proj 1) ys) b) := .equation (.proj 1 ys)
  have u := binaryComp (Machine.level k) _ _ ys board (Target.left arg)
  have v := binaryComp (Machine.level k) _ _ ys board (Target.right arg)
  exact Orient.selectYes (lessTest u v lt) (numeralEquation ys 1)

def autoEdge (hi : Proof Δ (Internal.lower (width k b) (.unary .succ i)))
    (hj : Proof Δ (Internal.lower (width k b) (.unary .succ j)))
    (lt : Proof Δ (Internal.lower (level k b j) (.unary .succ (level k b i)))) :
    Proof Δ (mem (automatic k b) (pair i j)) := by
  let ys : Fin 1 → Term n := Fin.cases b Fin.elim0
  have e := binaryComp (Δ := Δ) (Diagram.select (Machine.autoTest k)) (Machine.width k)
    (.proj 0) ys (.refl _) (.equation (.proj 0 ys))
  exact changeMem e (edge hi hj (autoAt lt))

def closeEq (k : Nat) (b g a : Term n) :
    Proof Δ (.eq (closedGraph k b g a) (sat (width k b) g (cat a (automatic k b)))) := by
  let ys := input b g a
  have board : Proof Δ (.eq (.app (.proj 0) ys) b) := .equation (.proj 0 ys)
  exact ternaryComp Diagram.saturate _ _ _ ys (unaryComp (Machine.width k) _ ys board)
    (.equation (.proj 1 ys)) (binaryComp Lists.append _ _ ys (.equation (.proj 2 ys))
      (unaryComp (Machine.automatic k) _ ys board))

def fromLevel (g a : Term n) (hi : Proof Δ (Internal.lower (width k b) (.unary .succ i)))
    (hj : Proof Δ (Internal.lower (width k b) (.unary .succ j)))
    (lt : Proof Δ (Internal.lower (level k b j) (.unary .succ (level k b i)))) :
    Proof Δ (below k b g a i j) :=
  changeMem (mapOne .rightCode (closeEq k b g a))
    (downKeep g hi hj (catRight a (autoEdge hi hj lt)))

/-- Every object of level at most j lies strictly below the permanent
slot j. This includes an ordinary object born after the boundary. -/
def belowRoof (g a : Term n) (hi : Proof Δ (Internal.lower (width k b) (.unary .succ i)))
    (hj : Proof Δ (slotBound k j)) (lt : Proof Δ (Internal.lower j (level k b i))) :
    Proof Δ (below k b g a i j) :=
  fromLevel g a hi (within b hj)
    (replaceBound (levelAt b hj).symmEq (.refl _) (incBound lt))

def chain (b g a : Term n) (hj : Proof Δ (slotBound k j))
    (lt : Proof Δ (Internal.lower j (.unary .succ i))) : Proof Δ (below k b g a i j) := by
  have hi : Proof Δ (slotBound k i) :=
    extendBound hj (extendBound (fitOfGap ((addSucc j .zero).eqTrans (mapOne .succ (addZero j)))) lt)
  exact belowRoof g a (within b hi) hj (replaceBound (.refl _) (levelAt b hi).symmEq lt)

def permanentPair (b g a : Term n) {u v : Nat} (h : u < v) (hv : v < k) :
    Proof Δ (below k b g a (.numeral u) (.numeral v)) :=
  chain b g a (Raise.numeralLe (v+1) k hv) (Raise.numeralLe (u+1) v h)

end TimeTravelZF.Inaccessible.Deduction.Permanent
