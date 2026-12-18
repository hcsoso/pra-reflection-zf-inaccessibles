import TimeTravelZF.BoundaryMergeWidth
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

def bridges (k : Nat) (u b z : Term n) :=
  Term.binary Diagram.intoSlot (.binary (Machine.region k) u (level k b z)) (image k u z)

def bridgeEq (k : Nat) (u b a d v j z : Term n) :
    Proof Δ (.eq (.ternary (Machine.Trip.bridgeCode k) u b (fields a d v j z))
      (bridges k u b z)) := by
  let ys := input u b (fields a d v j z)
  have arg : Proof Δ (.eq (.app Machine.arg ys) (fields a d v j z)) := .equation (.proj 2 ys)
  have dest := Target.right (Target.right (Target.right (Target.right arg)))
  have lvl := binaryComp (Machine.level k) (.proj 1) _ ys (.equation (.proj 1 ys)) dest
  have reg := binaryComp (Machine.region k) (.proj 0) _ ys (.equation (.proj 0 ys)) lvl
  have moved := binaryComp (Machine.Trip.shift k) _ Machine.Trip.offset ys dest (offsetEq _ _ _)
  exact (binaryComp Machine.toSlot _ _ ys reg moved).eqTrans
    (Target.intoLaw.prove Target.intoRules _ _ .zero).symmEq

def contains (a d v j : Term n) (hx : Proof Δ (Internal.lower (width k u) (.unary .succ x)))
    (le : Proof Δ (Internal.lower (level k b z) (level k u x))) :
    Proof Δ (mem (arrowsAt k u b (fields a d v j z)) (pair x (image k u z))) := by
  let ys := input u b (fields a d v j z)
  have e := binaryComp (Δ := Δ) Lists.append (Machine.Trip.relations k Machine.Trip.down)
    (Machine.Trip.bridgeCode k) ys (.refl _) (bridgeEq k u b a d v j z)
  exact changeMem e (catRight _ (Travel.Birth.columnMem _ (regionMember hx le)))

/-- The witness is taken on the left. Its original position relative to
the key and the right-hand roof is immaterial. -/
def bridge (a d v j : Term n) (hx : Proof Δ (Internal.lower (width k u) (.unary .succ x)))
    (hz : Proof Δ (Internal.lower (width k b) (.unary .succ z)))
    (le : Proof Δ (Internal.lower (level k b z) (level k u x))) :
    Proof Δ (mem (down (Return.copied k b a d u v j z)) (pair x (image k u z))) := by
  let q := fields a d v j z
  have hit := contains a d v j hx le
  exact changeMem (mapOne .rightCode (diagramEq k u b q))
    (changeMem (mapOne .rightCode (Permanent.closeEq _ _ _ _))
      (downKeep _ (leftBound b q hx) (rightBound u q hz) (catLeft _ hit)))

def ordinaryBound (hit : Proof Δ (Return.ordinary k b x a)) :
    Proof Δ (Internal.lower x (.numeral k)) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) assumeEq ?_
  have lt : Proof (upper x (.numeral k) :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
  exact .absurd (.impElim (.succNotZero a) ((PRA.under _ hit.symmEq).eqTrans (ordinaryNone b lt)))

def ordinaryLevel (hit : Proof Δ (Return.ordinary k b x (pair i r))) :
    Proof Δ (.eq (level k b x) i) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases x Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 1) ys) x) := .equation (.proj 1 ys)
  have cmp := (binaryComp .sub _ _ ys (numeralEquation ys k) idx).eqTrans
    ((mapTwo .sub (.refl _) (ordinaryBound hit).symmEq).eqTrans (subBound _ _))
  have read := (unaryComp .pred (Machine.ordinary k) ys hit).eqTrans (predSucc _)
  exact takeZero _ _ _ ys cmp (Target.left read)

def witness (N p a j : Term n) (hy : Proof Δ (Internal.lower (width k u) (.unary .succ y)))
    (hz : Proof Δ (Internal.lower (width k u) (.unary .succ z)))
    (roof : Proof Δ (Return.ordinary k u z (pair i r)))
    (low : Proof Δ (Internal.lower i (level k u y))) :
    Proof Δ (mem (down (Return.joined k N p u a j z)) (pair y (image k u z))) := by
  let e := Term.binary (Machine.upperEdges k) u .zero
  have old := Return.old N p .zero .zero .one e roof
  have wide := replaceBound (widthAfter k N p u .zero .zero .one e).symmEq (.refl _) (withinNext hz)
  exact bridge _ _ _ _ hy wide (replaceBound (ordinaryLevel old).symmEq (.refl _) low)
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
