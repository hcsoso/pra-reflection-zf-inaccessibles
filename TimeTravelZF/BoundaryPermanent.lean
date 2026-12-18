import TimeTravelZF.BoundaryBookSites
import TimeTravelZF.BoundaryBase
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

def slotBound (k : Nat) (i : Term n) := Internal.lower (.numeral k) (.unary .succ i)
def width (k : Nat) (b : Term n) := Term.unary (Machine.width k) b
def level (k : Nat) (b i : Term n) := Term.binary (Machine.level k) b i

variable {m : Nat} {xs : Fin m → Term n} {f h u v : Program m}

def less (a : Proof Δ (.eq (.app f xs) x)) (b : Proof Δ (.eq (.app h xs) y))
    (lt : Proof Δ (Internal.lower y (.unary .succ x))) (ok : Proof Δ (.eq (.app u xs) i)) :
    Proof Δ (.eq (.app (ifLt f h u v) xs) i) :=
  takeSucc _ _ _ xs ((binaryComp .sub _ _ xs b a).eqTrans
    (.impElim (zeroCases _) (diffLive lt))) ok

def lessTest (a : Proof Δ (.eq (.app f xs) x)) (b : Proof Δ (.eq (.app h xs) y))
    (lt : Proof Δ (Internal.lower y (.unary .succ x))) :
    Proof Δ (.eq (.app (Machine.ltP f h) xs) .one) :=
  less a b lt (numeralEquation xs 1)

def ordinaryNone (b : Term n) (lt : Proof Δ (slotBound k i)) :
    Proof Δ (.eq (.binary (Machine.ordinary k) b i) .zero) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases i Fin.elim0)
  exact less (Proof.equation (.proj 1 ys)) (numeralEquation ys k) lt (numeralEquation ys 0)

def levelAt (b : Term n) (lt : Proof Δ (slotBound k i)) :
    Proof Δ (.eq (level k b i) (.unary .succ i)) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases i Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 1) ys) i) := .equation (.proj 1 ys)
  exact less idx (numeralEquation ys k) lt (unaryComp .succ _ ys idx)

def roofAt (b : Term n) (lt : Proof Δ (slotBound k i)) :
    Proof Δ (.eq (.binary (Machine.roof k) b i) .one) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases i Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 1) ys) i) := .equation (.proj 1 ys)
  exact Orient.selectYes (lessTest idx (numeralEquation ys k) lt) (numeralEquation ys 1)

def pinned (c : Term n) (lt : Proof Δ (slotBound k i)) :
    Proof Δ (.eq (.binary (Machine.Trip.shift k) i c) i) := by
  let ys : Fin 2 → Term n := Fin.cases i (Fin.cases c Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  exact less idx (numeralEquation ys k) lt idx

def shifted (c : Term n) (hi : Proof Δ (Internal.lower i (.numeral k))) :
    Proof Δ (.eq (.binary (Machine.Trip.shift k) i c) (plus c i)) := by
  let ys : Fin 2 → Term n := Fin.cases i (Fin.cases c Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have no := (binaryComp .sub _ _ ys (numeralEquation ys k) idx).eqTrans
    ((mapTwo .sub (.refl _) hi.symmEq).eqTrans (subBound _ _))
  exact takeZero _ _ _ ys no (binaryComp .add _ _ ys (.equation (.proj 1 ys)) idx)

def widthEq (k : Nat) (b : Term n) :
    Proof Δ (.eq (width k b) (plus (.numeral k) (.unary Lists.size (fst b)))) := by
  let ys : Fin 1 → Term n := Fin.cases b Fin.elim0
  exact binaryComp .add _ _ ys (numeralEquation ys k) (unaryComp Lists.size _ ys (.refl _))

def within (b : Term n) (lt : Proof Δ (slotBound k i)) :
    Proof Δ (Internal.lower (width k b) (.unary .succ i)) :=
  extendBound (fitOfGap (widthEq k b).symmEq) lt
end TimeTravelZF.Inaccessible.Deduction.Permanent
