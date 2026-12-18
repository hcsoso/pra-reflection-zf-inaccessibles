import TimeTravelZF.BoundaryIncomingOrder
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

open Travel.Agreement.ProofTree.Depth.Ledger

def glueStep (hx : Proof Δ (Internal.lower d (.unary .succ x)))
    (hy : Proof Δ (Internal.lower d (.unary .succ y)))
    (hit : Proof Δ (mem g (pair x y))) :
    Proof Δ (mem (eqPart d g) (pair x y)) :=
  changeMem (Grid.closeEq _ _) (through hx hy (edge hx hy (Travel.Agreement.direct hit)) d)

/-- Walk backwards along the old alignment, cross the saved-slot
link, then follow the copied alignment forwards. -/
def path (hx : Proof Δ (Internal.lower d (.unary .succ x)))
    (hy : Proof Δ (Internal.lower d (.unary .succ y)))
    (hz : Proof Δ (Internal.lower d (.unary .succ z)))
    (hw : Proof Δ (Internal.lower d (.unary .succ w)))
    (old : Proof Δ (mem g (pair y x)))
    (join : Proof Δ (mem g (pair y z)))
    (new : Proof Δ (mem g (pair z w))) :
    Proof Δ (mem (eqPart d g) (pair x w)) := by
  have closed : Proof Δ (Floyd.closed d (eqPart d g)) := Floyd.completed _ _
  have rev := changeMem (Grid.closeEq d (Grid.address Grid.glue d g))
    (through hx hy (edge hx hy (Travel.Agreement.reverse old)) d)
  exact Floyd.compose closed hx hz hw hz
    (Floyd.compose closed hx hy hz hy rev (glueStep hy hz join)) (glueStep hz hw new)

def remember (N p : Term n) (hx : Proof Δ (inBoard k u x))
    (hy : Proof Δ (inBoard k u y)) (old : Proof Δ (Return.same u x y)) :
    Proof Δ (Return.same (Return.now k N p u) x y) := by
  let e := Term.binary (Machine.upperEdges k) u .zero
  let ys : Fin 3 → Term n := Fin.cases N (Fin.cases (pair p u) (Fin.cases (pair .zero (tag .zero .one e)) Fin.elim0))
  have st : Proof Δ (.eq (.app (.proj 1) ys) (pair p u)) := .equation (.proj 1 ys)
  have graph : Proof Δ (.eq (glue N p u .zero (tag .zero .one e)) (fst (fst (snd u)))) :=
    mapOne .leftCode (unaryComp .leftCode _ ys (unaryComp .rightCode _ ys (Target.right st)))
  have read := (mapOne .leftCode ((mapOne .rightCode
    (afterEq (Δ := Δ) k N p u .zero .zero .one e)).eqTrans (pairFields.right _ _))).eqTrans
      (pairFields.left _ _)
  have len := newWidth (Δ := Δ) k N p u .zero .zero .one e
  exact changeMem ((mapOne .leftCode (read.eqTrans (Permanent.closeEq _ _ _ _))).eqTrans
    (satEq _ _ _)) (glueStep (replaceBound len.symmEq (.refl _) (withinNext hx))
      (replaceBound len.symmEq (.refl _) (withinNext hy)) (changeMem graph old))

def samePairs (k : Nat) (u b q : Term n) :
    Proof Δ (.eq (.ternary (Machine.Trip.relations k Machine.Trip.same) u b q)
      (cat (fst (fst (snd u))) (.binary (Machine.Trip.shifted k true) (fst (fst (snd b))) (count u)))) := by
  let ys : Fin 3 → Term n := Fin.cases u (Fin.cases b (Fin.cases q Fin.elim0))
  have l := (unaryComp (Δ := Δ) Machine.Trip.same (.proj 0) ys
    (.equation (.proj 0 ys))).eqTrans (Return.sameEq u)
  have r := (unaryComp (Δ := Δ) Machine.Trip.same (.proj 1) ys
    (.equation (.proj 1 ys))).eqTrans (Return.sameEq b)
  exact binaryComp Lists.append _ _ ys l (binaryComp (Machine.Trip.shifted k true) _ _ ys r (offsetEq _ _ _))

def leftLink (k : Nat) (b a d v j z : Term n) (old : Proof Δ (Return.same u x y)) :
    Proof Δ (mem (glued k u b (fields a d v j z)) (pair x y)) :=
  changeMem (links _ _ _ _ _ _ _ _) (catLeft _ (catLeft _
    (changeMem (samePairs _ _ _ _) (catLeft _ old))))

def rightLink (k : Nat) (u a d v j z : Term n) (old : Proof Δ (Return.same b x y)) :
    Proof Δ (mem (glued k u b (fields a d v j z)) (pair (image k u x) (image k u y))) := by
  let op := Machine.Trip.edge k true
  refine changeMem (links _ _ _ _ _ _ _ _) (catLeft _ (catLeft _
    (changeMem (samePairs _ _ _ _) (catRight _ ?_))))
  exact (mapTwo Lists.member (.refl _) (shiftBoth k u x y).symmEq).eqTrans
    (.impElim ((Travel.Anchor.mapLaw op).prove (Travel.Anchor.mapRules _) _ _ _) old)

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
