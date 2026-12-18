import TimeTravelZF.BoundaryGraphAcross
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

open Travel.Inputs
def actualSlot (hx : Proof Δ (inBoard k b x)) (le : Proof Δ (Internal.lower x (.numeral k))) :
    Proof Δ (Return.ordinary k b x (Env.get (fst b) (.binary .sub x (.numeral k)))) := by
  let t := Term.binary .sub x (.numeral k)
  have start := (addSucc (Δ := Δ) (.numeral k) t).eqTrans (mapOne .succ le)
  have sum := (addAssoc (Δ := Δ) (.numeral k) (.unary .succ t)
    (.binary .sub (width k b) (.unary .succ x))).symmEq.eqTrans
      ((mapTwo .add start (.refl _)).eqTrans (hx.eqTrans (widthEq k b)))
  have gap := (cancelFirst (Δ := Δ) (.numeral k) _).symmEq.eqTrans
    ((mapTwo .sub sum (.refl _)).eqTrans (cancelFirst _ _))
  exact (Return.readEq b le).eqTrans (available (fitOfGap gap))

def rawLevel (hit : Proof Δ (Return.ordinary k b x a)) :
    Proof Δ (.eq (level k b x) (fst a)) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases x Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 1) ys) x) := .equation (.proj 1 ys)
  have cmp := (binaryComp .sub _ _ ys (numeralEquation ys k) idx).eqTrans
    ((mapTwo .sub (.refl _) (ordinaryBound hit).symmEq).eqTrans (subBound _ _))
  have read := (unaryComp .pred (Machine.ordinary k) ys hit).eqTrans (predSucc _)
  exact takeZero _ _ _ ys cmp (unaryComp .leftCode _ ys read)

def pairFirst {P Q : Program 2} {ys : Fin 2 → Term n} (e : Proof Δ (.eq (.app P ys) a)) :
    Proof Δ (.eq (fst (.app (pairCode.apply₂ P Q) ys)) a) :=
  (mapOne .leftCode (binaryComp .pairCode P Q ys e (.refl _))).eqTrans (pairFields.left _ _)

def carryLevel (k : Nat) (a p : Term n) :
    Proof Δ (.eq (fst (.binary (Machine.Trip.carry k) a p)) (fst a)) := by
  let ys : Fin 2 → Term n := Fin.cases a (Fin.cases p Fin.elim0)
  exact pairFirst (unaryComp .leftCode (.proj 0) ys (.equation (.proj 0 ys)))

def restoredDot (u q c r : Term n) (hit : Proof Δ (Return.ordinary k b x a)) :
    Proof Δ (Return.ordinary k (restored k u b q c r) (image k u x)
      (.binary (Machine.Trip.carry k) a (limits u q))) := by
  have src := rightOrdinary u q hit
  have le := ordinaryBound src
  have ds : Proof Δ (.eq (fst (restored k u b q c r)) (fst (output k u b q))) :=
    (pairFields.left _ _).eqTrans (boardDots _ _ _ _).symmEq
  exact (Return.readEq _ le).eqTrans ((mapTwo Lists.lookup ds (.refl _)).eqTrans
    ((Return.readEq _ le).symmEq.eqTrans src))

def copiedLevel (u q c r : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (.eq (level k (restored k u b q c r) (image k u x)) (level k b x)) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) ?_ ?_
  · have le : Proof (Internal.lower x (.numeral k) :: Δ) (Internal.lower x (.numeral k)) := assumeEq
    have hit := actualSlot (PRA.under _ hx) le
    exact (rawLevel (restoredDot u q c r hit)).eqTrans
      ((carryLevel _ _ _).eqTrans (rawLevel hit).symmEq)
  · have lt : Proof (upper x (.numeral k) :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
    exact (mapTwo (Machine.level k) (.refl _) (pinned (count u) lt)).eqTrans
      ((levelAt _ lt).eqTrans (levelAt _ lt).symmEq)

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
