import TimeTravelZF.BoundaryPositiveStamp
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

def endAt (k : Nat) (b : Term n) (h : Proof Δ (.eq (fst s) (savedPage (fst b) x))) :
    Proof Δ (.eq (.binary (Machine.ordinary k) s (width k b)) (.unary .succ x)) := by
  let ys : Fin 2 → Term n := Fin.cases s (Fin.cases (width k b) Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 1) ys) (width k b)) := .equation (.proj 1 ys)
  have ds := (unaryComp .leftCode (.proj 0) ys (Proof.equation (Δ := Δ) (.proj 0 ys))).eqTrans h
  have len := idx.eqTrans (widthEq k b)
  have cmp := (binaryComp .sub _ _ ys (numeralEquation ys k) len).eqTrans (subBound _ _)
  have offset := (binaryComp .sub _ _ ys len (numeralEquation ys k)).eqTrans (cancelFirst _ _)
  have here : Proof Δ (slot (savedPage (fst b) x) (.unary Lists.size (fst b)) x) :=
    (mapTwo Lists.lookup (extendEq _ _).symmEq (.refl _)).eqTrans (Travel.Birth.last _ _)
  exact takeZero _ _ _ ys cmp ((binaryComp Lists.lookup _ _ ys ds offset).eqTrans here)

def levelEnd (k : Nat) (b : Term n) (h : Proof Δ (.eq (fst s) (savedPage (fst b) (pair i r)))) :
    Proof Δ (.eq (level k s (width k b)) i) := by
  let ys : Fin 2 → Term n := Fin.cases s (Fin.cases (width k b) Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 1) ys) (width k b)) := .equation (.proj 1 ys)
  have cmp := (binaryComp .sub _ _ ys (numeralEquation ys k) (idx.eqTrans (widthEq k b))).eqTrans
    (subBound _ _)
  have read := (unaryComp .pred (Machine.ordinary k) ys (endAt k b h)).eqTrans (predSucc _)
  exact takeZero _ _ _ ys cmp (Target.left read)

def born (k : Nat) (N p b c i f e : Term n) :
    Proof Δ (.eq (.binary (Machine.ordinary k) (afterBirth k N p b c (tag i f e)) (width k b))
      (.unary .succ (record N p (width k b) i f))) :=
  endAt k b ((sameDots _ _ _ _ _ _ _ _).eqTrans (appendEq _ _ _ _ _ _ _ _))

def bornLevel (k : Nat) (N p b c i f e : Term n) :
    Proof Δ (.eq (level k (afterBirth k N p b c (tag i f e)) (width k b)) i) :=
  levelEnd k b ((sameDots _ _ _ _ _ _ _ _).eqTrans (appendEq _ _ _ _ _ _ _ _))

def down (b : Term n) := snd (fst (snd b))

def downAfter (k : Nat) (N p b c i f e : Term n) :
    Proof Δ (.eq (down (afterBirth k N p b c (tag i f e))) (snd (closed k N p b c (tag i f e)))) :=
  mapOne .rightCode ((mapOne .leftCode ((mapOne .rightCode (afterEq _ _ _ _ _ _ _ _)).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.left _ _))

def newBelow (N p b c f e : Term n) (hj : Proof Δ (slotBound k j))
    (low : Proof Δ (Internal.lower j i)) :
    Proof Δ (mem (down (afterBirth k N p b c (tag i f e))) (pair (width k b) j)) := by
  let s := enlarged k N p b c (tag i f e)
  have size : Proof Δ (Internal.lower (width k s) (.unary .succ (width k b))) :=
    fitOfGap ((addZero _).eqTrans (newWidth _ _ _ _ _ _ _ _).symmEq)
  have lvl : Proof Δ (.eq (level k s (width k b)) i) :=
    levelEnd k b (appendEq _ _ _ _ _ _ _ _)
  exact changeMem (downAfter _ _ _ _ _ _ _ _)
    (belowRoof _ _ size hj (replaceBound (.refl _) lvl.symmEq low))

end TimeTravelZF.Inaccessible.Deduction.Permanent
