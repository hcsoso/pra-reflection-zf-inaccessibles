import TimeTravelZF.TreeArithmetic

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan Lowering

variable {k : Nat} {xs : Fin k → Term n}

/-- Each equality gate adds one conjunct to the local rule. -/
structure Tests (Δ : List (Formula n)) (xs : Fin k → Term n) (p : Program k) (F : Formula n) where
  intro : Proof Δ F → Proof Δ (.eq (.app p xs) .one)
  elim : Proof Δ (.eq (.app p xs) .one) → Proof Δ F

def finalTest {p : Program k} {x : Term n} (a : Proof Δ (.eq (.app p xs) x)) :
    Tests Δ xs p (.eq x .one) where
  intro h := a.eqTrans h
  elim h := a.symmEq.eqTrans h

def guardTest {p q r : Program k} {x y : Term n} {F : Formula n}
    (a : Proof Δ (.eq (.app p xs) x)) (b : Proof Δ (.eq (.app q xs) y))
    (next : Tests Δ xs r F) : Tests Δ xs (gate p q r) (.conj (.eq x y) F) where
  intro h := gateIntro a b (.conjLeft h) (next.intro (.conjRight h))
  elim h :=
    let both := gateElim a b h
    .conjIntro (.conjLeft both) (next.elim (.conjRight both))

def tagTerm (i : Nat) (a : Term n) := Term.binary .nodeCode (.numeral i) a

def fixedEq (i : Nat) {p : Program k} {a : Term n} (h : Proof Δ (.eq (.app p xs) a)) :
    Proof Δ (.eq (.app (fixed i p) xs) (tagTerm i a)) :=
  binaryComp .nodeCode _ _ xs (numeralEquation xs i) h

def buildCell (s : Nat) {p q u v : Program k} {a g l r : Term n}
    (ha : Proof Δ (.eq (.app p xs) a)) (hg : Proof Δ (.eq (.app q xs) g))
    (hl : Proof Δ (.eq (.app u xs) l)) (hr : Proof Δ (.eq (.app v xs) r)) :
    Proof Δ (.eq (.app (cellP s p q u v) xs) (Stock.cellTerm (.numeral s) a g l r)) :=
  binaryComp .nodeCode _ _ xs
    (binaryComp .pairCode _ _ xs (numeralEquation xs s) (binaryComp .pairCode _ _ xs ha hg))
    (binaryComp .pairCode _ _ xs hl hr)

def input (x l r : Term n) : Fin 3 → Term n := Fin.cases x (Fin.cases l (Fin.cases r Fin.elim0))
def current : Program 3 := .proj 0
def leftP := leftCode.apply₁ (bodyP current)
def rightP := rightCode.apply₁ (bodyP current)
def opP := leftCode.apply₁ (rightCode.apply₁ (tagP current))
def argumentP := bodyP opP
def argument (x : Term n) := tl (instr x)
def contextP := contextOf.apply₁ current

def currentEq (x l r : Term n) : Proof Δ (.eq (.app current (input x l r)) x) :=
  .equation (.proj 0 (input x l r))

def leftEq (x l r : Term n) : Proof Δ (.eq (.app leftP (input x l r)) (lhs x)) :=
  unaryComp .leftCode _ _ (moreEq (currentEq x l r))

def rightEq (x l r : Term n) : Proof Δ (.eq (.app rightP (input x l r)) (rhs x)) :=
  unaryComp .rightCode _ _ (moreEq (currentEq x l r))

def argumentEq (x l r : Term n) : Proof Δ (.eq (.app argumentP (input x l r)) (argument x)) :=
  moreEq (unaryComp .leftCode _ _ (unaryComp .rightCode _ _ (firstEq (currentEq x l r))))

def readCtx {p : Program k} {x : Term n} (h : Proof Δ (.eq (.app p xs) x)) :
    Proof Δ (.eq (.app (contextOf.apply₁ p) xs) (ctx x)) :=
  (unaryComp contextOf _ _ h).eqTrans (contextEq _)

def cellLeft (s u g l r : Term n) : Proof Δ (.eq (lhs (Stock.cellTerm s u g l r)) l) :=
  (mapOne .leftCode (tailEq _ _)).eqTrans (pairFields.left _ _)

def cellRight (s u g l r : Term n) : Proof Δ (.eq (rhs (Stock.cellTerm s u g l r)) r) :=
  (mapOne .rightCode (tailEq _ _)).eqTrans (pairFields.right _ _)

def cellArgument (s : Term n) (j : Nat) (a g l r : Term n) :
    Proof Δ (.eq (argument (Stock.cellTerm s (tagTerm j a) g l r)) a) := by
  have header := headEq (Δ := Δ) (.binary .pairCode s (.binary .pairCode (tagTerm j a) g))
    (.binary .pairCode l r)
  have key := (mapOne .rightCode header).eqTrans (pairFields.right _ _)
  have op := (mapOne .leftCode key).eqTrans (pairFields.left _ _)
  exact (mapOne .rightCode (mapOne .pred op)).eqTrans (tailEq _ _)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
