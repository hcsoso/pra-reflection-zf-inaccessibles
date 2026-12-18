import TimeTravelZF.BoundaryPositiveOpening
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

def extrasEq (N p b c i f e : Term n) :
    Proof Δ (.eq (arrows N p b c (tag i f e)) (cat (down b) e)) := by
  let ys := input N (pair p b) (pair c (tag i f e))
  have st : Proof Δ (.eq (.app (.proj 1) ys) (pair p b)) := .equation (.proj 1 ys)
  have spec : Proof Δ (.eq (.app Machine.arg ys) (pair c (tag i f e))) := .equation (.proj 2 ys)
  have graph := unaryComp .leftCode _ ys (unaryComp .rightCode _ ys (Target.right st))
  exact binaryComp Lists.append _ _ ys (unaryComp .rightCode _ ys graph)
    (Target.right (Target.right (Target.right spec)))

def downBirth (N p c i f : Term n)
    (hx : Proof Δ (Internal.lower (.unary .succ (width k b)) (.unary .succ x)))
    (hy : Proof Δ (Internal.lower (.unary .succ (width k b)) (.unary .succ y)))
    (hit : Proof Δ (mem (cat (down b) e) (pair x y))) :
    Proof Δ (mem (down (afterBirth k N p b c (tag i f e))) (pair x y)) := by
  have w := newWidth (Δ := Δ) k N p b c i f e
  have old := changeMem (extrasEq N p b c i f e) hit
  apply changeMem (downAfter _ _ _ _ _ _ _ _)
  apply changeMem (mapOne .rightCode (closeEq _ _ _ _))
  exact downKeep _ (replaceBound w.symmEq (.refl _) hx) (replaceBound w.symmEq (.refl _) hy)
    (catLeft _ old)

def preserve (N p c i f e : Term n)
    (hx : Proof Δ (Internal.lower (width k b) (.unary .succ x)))
    (hy : Proof Δ (Internal.lower (width k b) (.unary .succ y)))
    (hit : Proof Δ (mem (down b) (pair x y))) :
    Proof Δ (mem (down (afterBirth k N p b c (tag i f e))) (pair x y)) :=
  downBirth N p c i f (withinNext hx) (withinNext hy) (catLeft _ hit)

def regionTest (le : Proof Δ (Internal.lower i (level k b x))) :
    Proof Δ (passes (Machine.regionTest k) x (pair b i)) := by
  let ys : Fin 2 → Term n := Fin.cases x (Fin.cases (pair b i) Fin.elim0)
  have arg : Proof Δ (.eq (.app (.proj 1) ys) (pair b i)) := .equation (.proj 1 ys)
  have lvl := binaryComp (Machine.level k) _ (.proj 0) ys (Target.left arg) (.equation (.proj 0 ys))
  have cmp := (binaryComp .sub _ _ ys lvl (Target.right arg)).eqTrans
    ((mapTwo .sub (.refl _) le.symmEq).eqTrans (subBound _ _))
  exact takeZero _ _ _ ys cmp (numeralEquation ys 1)

def regionMember (hx : Proof Δ (Internal.lower (width k b) (.unary .succ x)))
    (le : Proof Δ (Internal.lower i (level k b x))) :
    Proof Δ (mem (.binary (Machine.region k) b i) x) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases i Fin.elim0)
  have w := unaryComp (Δ := Δ) (Machine.width k) (.proj 0) ys (.equation (.proj 0 ys))
  have eq := binaryComp (Lists.selectBy (Machine.regionTest k)) _ .pairCode ys
    (unaryComp Lists.indices _ ys w) (.refl _)
  exact changeMem eq (selected (regionTest le) (indexMem hx))

def roofAbove (N p c : Term n)
    (hx : Proof Δ (Internal.lower (width k b) (.unary .succ x)))
    (le : Proof Δ (Internal.lower i (level k b x))) :
    Proof Δ (mem (down (afterBirth k N p b c (roofLabel k b i))) (pair x (width k b))) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases i Fin.elim0)
  have w := unaryComp (Δ := Δ) (Machine.width k) (.proj 0) ys (.equation (.proj 0 ys))
  have eq := (binaryComp Machine.toSlot (Machine.region k) _ ys (.refl _) w).eqTrans
    (Target.intoLaw.prove Target.intoRules _ _ .zero).symmEq
  exact downBirth N p c i .one (withinNext hx) (withinSelf _)
    (catRight _ (changeMem eq (Travel.Birth.columnMem _ (regionMember hx le))))

def firstBelow (N : Term n) (j : Term n) (h : Proof Δ (slotBound k j))
    (low : Proof Δ (Internal.lower j i)) :
    Proof Δ (mem (down (second k N i)) (pair (.numeral k) j)) := by
  have hi : Proof Δ (Internal.lower (width k (first k N i)) (.unary .succ (.numeral k))) :=
    fitOfGap ((addZero _).eqTrans (firstWidth k N i).symmEq)
  refine preserve _ _ _ _ _ _ hi (within _ h) ?_
  exact (mapTwo Lists.member (.refl _) (mapTwo .pairCode (openingWidth k N).symmEq (.refl j))).eqTrans
    (newBelow _ _ _ _ _ _ h low)
end TimeTravelZF.Inaccessible.Deduction.Permanent
