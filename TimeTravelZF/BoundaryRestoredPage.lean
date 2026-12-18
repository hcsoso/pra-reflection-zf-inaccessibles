import TimeTravelZF.BoundaryReturnedRoof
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

variable {e f : Term n}

def controlEq (eq : Proof Δ (.eq b (Target.body d g m c))) :
    Proof Δ (.eq (controls b) c) :=
  (mapOne .rightCode ((mapOne .rightCode ((mapOne .rightCode eq).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.right _ _))).eqTrans (pairFields.right _ _)

def batchControl (k : Nat) (N p b i : Term n) (h : Nat) :
    Proof Δ (.eq (controls (Series.body k N p b i h)) (controls b)) := by
  induction h with
  | zero => exact .refl _
  | succ h ih =>
    exact (controlEq (afterEq k N (Series.logAt k N p b i h) (Series.body k N p b i h)
      (Series.flag h) i .one (.binary (Machine.upperEdges k) (Series.body k N p b i h) i))).eqTrans ih

def batchPaid (k : Nat) (N p d g m c r i : Term n) (h : Nat) :
    Proof Δ (.eq (controls (Series.body k N p (chargedBody d g m c r) i h)) (pair c r)) :=
  (batchControl _ _ _ _ _ _).eqTrans (controlEq (.refl _))

def stamps (k : Nat) (u b q : Term n) :=
  Term.ternary (Machine.Trip.relations k Machine.Trip.readMarks) u b q

def stampEq (k : Nat) (u b q : Term n) :
    Proof Δ (.eq (stamps k u b q) (cat (companions u)
      (.binary (Machine.Trip.shifted k true) (companions b) (count u)))) := by
  let ys : Fin 3 → Term n := Fin.cases u (Fin.cases b (Fin.cases q Fin.elim0))
  have past := (unaryComp (Δ := Δ) Machine.Trip.readMarks (.proj 0) ys
    (.equation (.proj 0 ys))).eqTrans (Return.marksEq u)
  have now := (unaryComp (Δ := Δ) Machine.Trip.readMarks (.proj 1) ys
    (.equation (.proj 1 ys))).eqTrans (Return.marksEq b)
  exact binaryComp Lists.append _ _ ys past
    (binaryComp (Machine.Trip.shifted k true) _ _ ys now (offsetEq _ _ _))

/-- The next draw spends the archived board's budget, independently of
the credit on any of the copied dots. -/
def restored (k : Nat) (u b q c r : Term n) :=
  chargedBody (combined k u b q) (diagram k u b q) (stamps k u b q) c r

def restoreEq (k : Nat) (b q : Term n) (budget : Proof Δ (.eq (controls u) (pair c r))) :
    Proof Δ (.eq (output k u b q) (restored k u b q c r)) :=
  (outputEq _ _ _ _).eqTrans (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) budget)))

def keepMark (k : Nat) (b q c r : Term n) (mark : Proof Δ (mem (companions u) e)) :
    Proof Δ (mem (companions (restored k u b q c r)) e) := by
  have read : Proof Δ (.eq (companions (restored k u b q c r)) (stamps k u b q)) :=
    (mapOne .leftCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
      (pairFields.right _ _))).eqTrans (pairFields.left _ _)
  exact changeMem (read.eqTrans (stampEq _ _ _ _)) (catLeft _ mark)

def keepDot (b q c r : Term n) (hit : Proof Δ (Return.ordinary k u x a)) :
    Proof Δ (Return.ordinary k (restored k u b q c r) x a) := by
  have le := ordinaryBound hit
  have old := (Return.readEq u le).symmEq.eqTrans hit
  exact (Return.readEq _ le).eqTrans ((mapTwo Lists.lookup (pairFields.left _ _)
    (.refl _)).eqTrans (Travel.Birth.old _ old))

def restoredWidth (k : Nat) (u b q c r : Term n) :
    Proof Δ (.eq (width k (joined k u b q)) (width k (restored k u b q c r))) := by
  have dots := (mapOne .leftCode (joinEq (Δ := Δ) k u b q)).eqTrans (pairFields.left _ _)
  exact (widthEq _ _).eqTrans ((mapTwo .add (.refl _) (mapOne Lists.size
    (dots.eqTrans (pairFields.left _ _).symmEq))).eqTrans (widthEq _ _).symmEq)

def keepBound (b q c r : Term n) (hx : Proof Δ (inBoard k u x)) :
    Proof Δ (inBoard k (restored k u b q c r) x) :=
  replaceBound (restoredWidth _ _ _ _ _ _) (.refl _) (leftBound b q hx)

def copyBound (u q c r : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (inBoard k (restored k u b q c r) (image k u x)) :=
  replaceBound (restoredWidth _ _ _ _ _ _) (.refl _) (rightBound u q hx)

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
