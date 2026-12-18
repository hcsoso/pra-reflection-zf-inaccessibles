import TimeTravelZF.BoundaryPositiveRead
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

variable {f e : Term n}

def companions (b : Term n) := fst (snd (snd b))

def markEq (N p e : Term n) (len : Proof Δ (.eq (width k b) (.unary .succ x)))
    (prior : Proof Δ (.eq (level k b x) i)) :
    Proof Δ (.eq (marks k N p b .one (tag i .one e)) (cell (pair x (.unary .succ x)) .zero)) := by
  let ys := input N (pair p b) (pair .one (tag i .one e))
  have st : Proof Δ (.eq (.app (.proj 1) ys) (pair p b)) := .equation (.proj 1 ys)
  have arg : Proof Δ (.eq (.app Machine.arg ys) (pair .one (tag i .one e))) := .equation (.proj 2 ys)
  have w := (unaryComp (Machine.width k) _ ys (Target.right st)).eqTrans len
  have last := (unaryComp .pred _ ys w).eqTrans (predSucc x)
  have lvl := (binaryComp (Machine.level k) _ _ ys (Target.right st) last).eqTrans prior
  have same := Orient.equalYes lvl (Target.left (Target.right arg))
  have both : Proof Δ (.eq (.app (andP Machine.continued Machine.isRoof) ys) .one) :=
    Orient.selectYes (Target.left arg) (Target.left (Target.right (Target.right arg)))
  have yes : Proof Δ (.eq (.app (Machine.markTest k) ys) .one) := Orient.selectYes both same
  exact Orient.selectYes yes (binaryComp .nodeCode _ _ ys
    (binaryComp .pairCode _ _ ys last w) (numeralEquation ys 0))

def marksAfter (k : Nat) (N p b c i f e : Term n) :
    Proof Δ (.eq (companions (afterBirth k N p b c (tag i f e))) (marked k N p b c (tag i f e))) :=
  (mapOne .leftCode ((mapOne .rightCode ((mapOne .rightCode
    (afterEq _ _ _ _ _ _ _ _)).eqTrans (pairFields.right _ _))).eqTrans
      (pairFields.right _ _))).eqTrans (pairFields.left _ _)

def companion (N p e : Term n) (len : Proof Δ (.eq (width k b) (.unary .succ x)))
    (prior : Proof Δ (.eq (level k b x) i)) :
    Proof Δ (mem (companions (afterBirth k N p b .one (tag i .one e))) (pair x (.unary .succ x))) :=
  changeMem (marksAfter _ _ _ _ _ _ _ _)
    (catRight _ (changeMem (markEq N p e len prior) (memHead _ _)))

def openingWidth (k : Nat) (N : Term n) :
    Proof Δ (.eq (width k (opening k N)) (.numeral k)) :=
  (widthEq _ _).eqTrans ((mapTwo .add (.refl _)
    ((mapOne Lists.size (pairFields.left _ _)).eqTrans sizeNil)).eqTrans (addZero _))

def firstWidth (k : Nat) (N i : Term n) :
    Proof Δ (.eq (width k (first k N i)) (.numeral (k+1))) :=
  (widthAfter _ _ _ _ _ _ _ _).eqTrans (mapOne .succ (openingWidth _ _))

def firstLevel (k : Nat) (N i : Term n) :
    Proof Δ (.eq (level k (first k N i) (.numeral k)) i) :=
  (mapTwo (Machine.level k) (.refl _) (openingWidth k N).symmEq).eqTrans
    (bornLevel _ _ _ _ _ _ _ _)

def secondWidth (k : Nat) (N i : Term n) :
    Proof Δ (.eq (width k (second k N i)) (.numeral (k+2))) :=
  (widthAfter _ _ _ _ _ _ _ _).eqTrans (mapOne .succ (firstWidth _ _ _))

def openingMark (k : Nat) (N i : Term n) :
    Proof Δ (mem (companions (second k N i)) (pair (.numeral k) (.numeral (k+1)))) :=
  companion _ _ _ (firstWidth k N i) (firstLevel k N i)

def secondBelow (N : Term n) (j : Term n) (h : Proof Δ (slotBound k j))
    (low : Proof Δ (Internal.lower j i)) :
    Proof Δ (mem (down (second k N i)) (pair (.numeral (k+1)) j)) :=
  (mapTwo Lists.member (.refl _) (mapTwo .pairCode (firstWidth k N i).symmEq (.refl j))).eqTrans
    (newBelow _ _ _ _ _ _ h low)

def chainAfter (N p b c i f e : Term n) (hj : Proof Δ (slotBound k j))
    (lt : Proof Δ (Internal.lower j (.unary .succ x))) :
    Proof Δ (mem (down (afterBirth k N p b c (tag i f e))) (pair x j)) :=
  changeMem (downAfter _ _ _ _ _ _ _ _) (chain _ _ _ hj lt)

end TimeTravelZF.Inaccessible.Deduction.Permanent
