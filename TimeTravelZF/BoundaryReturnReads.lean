import TimeTravelZF.BoundaryPositiveTrip
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Return
open Sequence.Journey (addr)
variable {z w q : Term n}

variable {f e : Term n}

def tailEq (N p x i f : Term n) :
    Proof Δ (.eq (.unary .rightCode (record N p x i f))
      (pair f (pair (.unary Lists.size p) (pair N (indices x))))) := pairFields.right _ _

def flagEq (N p x i f : Term n) :
    Proof Δ (.eq (.unary Machine.Trip.flag (record N p x i f)) f) := by
  let ys : Fin 1 → Term n := Fin.cases (record N p x i f) Fin.elim0
  exact Target.left (xs := ys) (f := .rightCode) (tailEq _ _ _ _ _)

def tickEq (N p x i f : Term n) :
    Proof Δ (.eq (tick (record N p x i f)) (.unary Lists.size p)) := by
  let ys : Fin 1 → Term n := Fin.cases (record N p x i f) Fin.elim0
  exact Target.left (Target.right (xs := ys) (f := .rightCode) (tailEq _ _ _ _ _))

def creditEq (N p x i f : Term n) :
    Proof Δ (.eq (credit (record N p x i f)) N) := by
  let ys : Fin 1 → Term n := Fin.cases (record N p x i f) Fin.elim0
  exact Target.left (Target.right (Target.right (xs := ys) (f := .rightCode) (tailEq _ _ _ _ _)))

def historyEq (N p x i f : Term n) :
    Proof Δ (.eq (history (record N p x i f)) (indices x)) := by
  let ys : Fin 1 → Term n := Fin.cases (record N p x i f) Fin.elim0
  exact Target.right (Target.right (Target.right (xs := ys) (f := .rightCode) (tailEq _ _ _ _ _)))

def readEq (b : Term n) (le : Proof Δ (Internal.lower x (.numeral k))) :
    Proof Δ (.eq (.binary (Machine.ordinary k) b x)
      (.binary Lists.lookup (fst b) (.binary .sub x (.numeral k)))) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases x Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 1) ys) x) := .equation (.proj 1 ys)
  have cmp := (binaryComp .sub _ _ ys (numeralEquation ys k) idx).eqTrans
    ((mapTwo .sub (.refl _) le.symmEq).eqTrans (subBound _ _))
  exact takeZero _ _ _ ys cmp (binaryComp Lists.lookup _ _ ys
    (unaryComp .leftCode (.proj 0) ys (.equation (.proj 0 ys)))
    (binaryComp .sub _ _ ys idx (numeralEquation ys k)))

def old (N p c i f e : Term n) (hit : Proof Δ (ordinary k b x a)) :
    Proof Δ (ordinary k (afterBirth k N p b c (tag i f e)) x a) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) ?_ ?_
  · have le : Proof (Internal.lower x (.numeral k) :: Δ) (Internal.lower x (.numeral k)) := assumeEq
    have src := (readEq b le).symmEq.eqTrans (PRA.under _ hit)
    have ds := (sameDots (Δ := Internal.lower x (.numeral k) :: Δ) k N p b c i f e).eqTrans
      (appendEq _ _ _ _ _ _ _ _)
    exact (readEq _ le).eqTrans ((mapTwo Lists.lookup ds (.refl _)).eqTrans (Travel.Birth.old _ src))
  · have lt : Proof (upper x (.numeral k) :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
    exact .absurd (.impElim (.succNotZero a) ((PRA.under _ hit.symmEq).eqTrans (ordinaryNone b lt)))

def selfAfter (N p c i f e : Term n)
    (hx : Proof Δ (Internal.lower (width k b) (.unary .succ x))) :
    Proof Δ (same (afterBirth k N p b c (tag i f e)) x x) := by
  have graph := (mapOne .leftCode ((mapOne .rightCode
    (afterEq (Δ := Δ) k N p b c i f e)).eqTrans (pairFields.right _ _))).eqTrans (pairFields.left _ _)
  have le := replaceBound (newWidth k N p b c i f e).symmEq (.refl _) (withinNext hx)
  exact changeMem (mapOne .leftCode graph) (changeMem (mapOne .leftCode (Permanent.closeEq _ _ _ _))
    (reflexive _ _ le))

end Return
end TimeTravelZF.Inaccessible.Deduction.Permanent
