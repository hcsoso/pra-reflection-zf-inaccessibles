import TimeTravelZF.FundDemand

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Funding
open Script.Scan Anchor Lowering Exit Reindex Placement
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def reserveMap (e : Proof Δ (.eq a b)) : Proof Δ (.eq (reserve a) (reserve b)) :=
  mapTwo .add (.refl _) (mapTwo .mul (.refl _) e)

def reserveMono (e : Proof Δ (Internal.lower a b)) :
    Proof Δ (Internal.lower (reserve a) (reserve b)) := by
  have h := (mapTwo .mul (.refl (.numeral 4)) e.symmEq).eqTrans (mulAdd _ _ _)
  exact fitOfGap ((addAssoc _ _ _).eqTrans (mapTwo .add (.refl (.numeral 5)) h.symmEq))

def addFour (x : Term n) : Proof Δ (.eq (plus x (.numeral 4)) (Multi.four x)) :=
  (addSucc _ _).eqTrans (mapOne .succ ((addSucc _ _).eqTrans (mapOne .succ
    ((addSucc _ _).eqTrans (mapOne .succ ((addSucc _ _).eqTrans (mapOne .succ (addZero _))))))))

def reserveNext (x : Term n) :
    Proof Δ (.eq (reserve (.unary .succ x)) (Multi.four (reserve x))) :=
  (mapTwo .add (.refl _) (mulSucc _ _)).eqTrans
    ((addAssoc _ _ _).symmEq.eqTrans (addFour _))

def fourMore (e : Proof Δ (Internal.lower a b)) :
    Proof Δ (Internal.lower (Multi.four a) (Multi.four b)) :=
  incBound (incBound (incBound (incBound e)))

def pay (e : Proof Δ (Internal.lower a (cost x)))
    (d : Proof Δ (.eq (depth x) (.unary .succ y))) (small : Proof Δ (Internal.lower y (depth l))) :
    Proof Δ (Internal.lower a (Multi.four (cost l))) :=
  extendBound (replaceBound (.refl _) ((reserveMap d).eqTrans (reserveNext _)) e)
    (fourMore (reserveMono small))

def minimum (e : Proof Δ (Internal.lower a (cost x))) :
    Proof Δ (Internal.lower a (.numeral 5)) :=
  extendBound e (fitOfGap (.refl (cost x)))

def enough (e : Proof Δ (Internal.lower (Birth.amount s) (cost x))) : Proof Δ (room s) :=
  withinPrev (withinPrev (withinPrev (minimum e)))

def release (e : Proof Δ (Internal.lower a (Multi.four b))) :
    Proof Δ (Internal.lower a (.unary .succ b)) :=
  withinPrev (withinPrev (withinPrev e))

def treeEq (x : Term n) : Proof Δ (.eq (.unary treeBudget x) (larger (cost x) (demand x))) := by
  let ys : Fin 1 → Term n := Fin.cases x Fin.elim0
  have h : Proof Δ (.eq (.app Numeric.scan ys) (summary x)) := .refl _
  exact maximumEq (binaryComp .add _ _ ys (numeralEquation ys 5)
    (binaryComp .mul _ _ ys (numeralEquation ys 4) (unaryComp .leftCode _ _ h)))
    (unaryComp .leftCode _ _ (unaryComp .rightCode _ _ h))

def budgetEq (test : Program 4) (p : Term n) :
    Proof Δ (.eq ((source test).budget p)
      (larger (cost (Reindex.root p)) (demand (Reindex.root p)))) := by
  let ys : Fin 1 → Term n := Fin.cases p Fin.elim0
  have e := (unaryComp (Δ := Δ) treeBudget compiler ys (.refl _)).eqTrans (treeEq _)
  have big := Proof.conjLeft (maxBounds (Δ := Δ) (cost (Reindex.root p)) (demand (Reindex.root p)))
  have live := positiveOf (withinPrev (withinPrev (withinPrev (withinPrev (minimum big)))))
  exact (mapOne .succ (unaryComp .pred _ ys e)).eqTrans
    (Proof.impElim (zeroCases _) live).symmEq

end TreeScan.Travel.Funding

end TimeTravelZF.Aux.Replay.Numeric.Internal
