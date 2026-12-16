import TimeTravelZF.ExitCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Exit
open Script.Scan Anchor Lowering
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg : Term n}

def start (N s g : Term n) := Birth.prior N s (index s g) .zero
def markIndex (N s g : Term n) := Birth.count (start N s g)
def branch (pc w : Term n) := Term.binary branchCode pc w
def saved (N s g frame xs : Term n) :=
  let m := markIndex N s g
  push (denial m (.unary .succ m) frame xs) xs

def startEq (N s g : Term n) :
    Proof Δ (.eq (markIndex N s g) (plus (Birth.count s) (.numeral 2))) := by
  let x := index s g
  let k : Term n := .numeral 2
  have e := Birth.loopZero (Δ := Δ) N (Birth.mid N s x k)
  have m := Birth.growIns.widthEq (Δ := Δ) k (Birth.beginIns N s x k)
  exact (mapOne Lists.size (mapOne .leftCode (mapOne .rightCode e))).eqTrans (m.eqTrans
    (mapTwo .add (mapOne Lists.size (Birth.prepareDots N s x k)) (.refl _)))

def saveEq (N s g frame xs : Term n) :
    Proof Δ (.eq (.ternary saveChoice s frame xs) (saved N s g frame xs)) := by
  let ys := input s frame xs
  have state : Proof Δ (.eq (.app (.proj 0) ys) s) := .equation (.proj 0 ys)
  have w : Proof Δ (.eq (.app (.proj 1) ys) frame) := .equation (.proj 1 ys)
  have old : Proof Δ (.eq (.app (.proj 2) ys) xs) := .equation (.proj 2 ys)
  have width := (unaryComp boardWidth _ ys state).eqTrans (widthEq s)
  have key := (binaryComp .add _ _ ys width (numeralEquation ys 2)).eqTrans (startEq N s g).symmEq
  have mark := (binaryComp .add _ _ ys key (oneEq ys)).eqTrans
    ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _)))
  have info := binaryComp .pairCode _ _ ys key
    (binaryComp .pairCode _ _ ys mark (binaryComp .pairCode _ _ ys w old))
  exact binaryComp .nodeCode _ _ ys
    (binaryComp .nodeCode _ _ ys (numeralEquation ys 6) info) old

def branchEq (pc w : Term n) :
    Proof Δ (.eq (branch pc w) (Env.packed .zero pc .zero (.unary bindings w))) := by
  let ys : Fin 2 → Term n := Fin.cases pc (Fin.cases w Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) pc) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) w) := .equation (.proj 1 ys)
  have z := numeralEquation (Δ := Δ) ys 0
  exact binaryComp .pairCode _ _ ys z (binaryComp .pairCode _ _ ys p
    (binaryComp .pairCode _ _ ys z (unaryComp bindings _ ys q)))

def branchTarget (w : Term n) (row : Proof Δ (Travel.slot p pc l)) :
    Proof Δ (.eq (target p (branch pc w)) (push l (.unary .succ pc))) := by
  have e := branchEq (Δ := Δ) pc w
  have kind := (mapOne .leftCode e).eqTrans (pairFields.left _ _)
  have pcEq := (mapOne .leftCode ((mapOne .rightCode e).eqTrans (pairFields.right _ _))).eqTrans
    (pairFields.left _ _)
  exact (ordinary kind ((mapTwo Lists.lookup (.refl _) pcEq).eqTrans row)).eqTrans
    (mapTwo .nodeCode (.refl _) (mapOne .succ pcEq))

end TreeScan.Travel.Exit

end TimeTravelZF.Aux.Replay.Numeric.Internal
