import TimeTravelZF.GraphSelect

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Grid
open Script.Scan
variable {x y i j k g h a b c d t u v : Term n}

def indices (d : Term n) := Term.unary Lists.indices d
def addLast : Program 2 :=
  Lists.append.apply₂ (.proj 1) (nodeCode.apply₂ (.proj 0) (constNat 2 0))

def indicesNext (d : Term n) : Proof Δ (.eq (indices (.unary .succ d)) (cat (indices d) (push d .zero))) := by
  let ys : Fin 2 → Term n := Fin.cases d (Fin.cases (indices d) Fin.elim0)
  have eq : Proof Δ (.eq (indices (.unary .succ d)) (.app addLast ys)) :=
    .equation (.recSucc (.zero 0) addLast Fin.elim0 d)
  exact eq.eqTrans (binaryComp Lists.append (.proj 1) _ ys (.equation (.proj 1 ys))
    (binaryComp .nodeCode (.proj 0) _ ys (.equation (.proj 0 ys)) (numeralEquation ys 0)))

def indexHere (i : Term n) : Proof Δ (mem (indices (.unary .succ i)) i) :=
  changeMem (indicesNext _) (catRight _ (memHead _ _))

def indexNext (h : Proof Δ (mem (indices d) i)) : Proof Δ (mem (indices (.unary .succ d)) i) :=
  changeMem (indicesNext _) (catLeft _ h)

def indexPlus (i k : Term n) : Proof Δ (mem (indices (plus (.unary .succ i) k)) i) := by
  let l := Term.binary Lists.member (indices (plus (.unary .succ (rise i)) (.var 0))) (rise i)
  have h : Proof Δ ((Formula.eq l .one).instantiate k) := by
    refine eqInd l .one k ?_ ?_
    · simp only [l,indices,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact changeMem (mapOne Lists.indices (addZero _)) (indexHere _)
    · simp only [l,indices,plus,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact changeMem (mapOne Lists.indices (addSucc _ _)) (indexNext assumeEq)
  simpa only [l,mem,indices,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using h

def indexMem (h : Proof Δ (Internal.lower d (.unary .succ i))) :
    Proof Δ (mem (indices d) i) :=
  changeMem (mapOne Lists.indices h.symmEq) (indexPlus _ _)

def address (test : Program 2) (d p : Term n) := Term.binary (Diagram.select test) d p

def selectEq (test : Program 2) (d p : Term n) :
    Proof Δ (.eq (address test d p) (chosen test (rows (indices d) (indices d)) p)) := by
  let ys : Fin 2 → Term n := Fin.cases d (Fin.cases p Fin.elim0)
  have r := unaryComp (Δ := Δ) Lists.indices (.proj 0) ys (.equation (.proj 0 ys))
  exact binaryComp (Lists.selectBy test) _ (.proj 1) ys
    (binaryComp (Lists.fold (.zero 1) rowsStep) _ _ ys r r) (.equation (.proj 1 ys))

def edge {f : Program 2} (l : Proof Δ (Internal.lower d (.unary .succ i)))
    (r : Proof Δ (Internal.lower d (.unary .succ j))) (test : Proof Δ (passes f (pair i j) a)) :
    Proof Δ (mem (address f d a) (pair i j)) :=
  changeMem (selectEq _ _ _) (selected test (gridMem (indexMem l) (indexMem r)))

end TreeScan.Travel.Grid

end TimeTravelZF.Aux.Replay.Numeric.Internal
