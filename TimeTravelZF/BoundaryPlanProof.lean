import TimeTravelZF.BoundaryBirthFold
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Script.Scan
namespace Target

def rightZero : Proof Δ (.eq (.unary .rightCode .zero) .zero) := by
  let xs : Fin 1 → Term n := Fin.cases .zero Fin.elim0
  let offset := sub.apply₂ (.proj 0) (mul.apply₂ rootCode rootCode)
  have off : Proof Δ (.eq (.app offset xs) .zero) :=
    (binaryComp .sub (.proj 0) _ xs (.equation (.proj 0 xs)) (.refl _)).eqTrans (zeroSub _)
  have test := (binaryComp .sub rootCode offset xs rootZero off).eqTrans (zeroSub _)
  exact takeZero _ _ _ xs test ((binaryComp .sub offset rootCode xs off rootZero).eqTrans (zeroSub _))

def roofSpec (b : Term n) :=
  pair .zero (pair .one (.binary (Machine.upperEdges 0) b .zero))

def roof (b : Term n) :
    Proof Δ (.eq (.binary (Machine.plan 0) b .one) (.unary .succ (roofSpec b))) := by
  let xs : Fin 2 → Term n := Fin.cases b (Fin.cases .one Fin.elim0)
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases .zero Fin.elim0)
  have i : Proof Δ (.eq (.app (.proj 1) xs) .one) := .equation (.proj 1 xs)
  have raw := (unaryComp .pred _ xs i).eqTrans (predSucc .zero)
  have tag := (unaryComp .leftCode _ xs raw).eqTrans leftZero
  have data := (unaryComp .rightCode _ xs raw).eqTrans rightZero
  have v : Proof Δ (.eq (.app (.proj 1) ys) .zero) := .equation (.proj 1 ys)
  have code := binaryComp (Δ := Δ) .pairCode _ (Machine.upperEdges 0) ys (numeralEquation ys 1) (.refl _)
  have offer := unaryComp .succ _ ys (binaryComp .pairCode _ _ ys v code)
  have test := (binaryComp .sub _ _ ys v (numeralEquation ys 0)).eqTrans (zeroSub _)
  have result : Proof Δ (.eq (.app (Machine.roofPlan 0) ys) (.unary .succ (roofSpec b))) :=
    takeZero _ _ _ ys test offer
  exact takeSucc (.proj 1) _ _ xs (i := .zero) i (takeZero _ _ _ xs tag
    ((binaryComp (Machine.roofPlan 0) (.proj 0) _ xs (.equation (.proj 0 xs)) data).eqTrans result))

def execute (planner : Program 2) (update : Program 3) (N p b c i u : Term n)
    (ok : Proof Δ (.eq (.binary planner b i) (.unary .succ u))) :
    Proof Δ (.eq (.ternary (Machine.execute planner update) N (pair p b) (pair c i))
      (.unary .succ (.ternary update N (pair p b) (pair c u)))) := by
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases (pair p b) (Fin.cases (pair c i) Fin.elim0))
  have arg : Proof Δ (.eq (.app Machine.arg xs) (pair c i)) := .equation (.proj 2 xs)
  have st : Proof Δ (.eq (.app (.proj 1) xs) (pair p b)) := .equation (.proj 1 xs)
  have res := (binaryComp planner _ _ xs (right st) (right arg)).eqTrans ok
  have val := (unaryComp .pred _ xs res).eqTrans (predSucc u)
  have payload := binaryComp .pairCode _ _ xs (left arg) val
  exact takeSucc _ _ _ xs res (unaryComp .succ _ xs
    (ternaryComp update (.proj 0) _ _ xs (.equation (.proj 0 xs)) st payload))

def addRoof (N p b c : Term n) :=
  Term.ternary (Machine.commitCode 0) N (pair p b) (pair c (roofSpec b))

def roofBirth (N p b c : Term n) :
    Proof Δ (.eq (birth N (pair p b) c .one) (.unary .succ (addRoof N p b c))) :=
  execute _ _ N p b c .one _ (roof b)

def emptyBody (N : Term n) := pair .zero (pair (pair .zero .zero) (pair .zero (pair N .zero)))
def firstRoof (N : Term n) := addRoof (.unary .succ N) .zero (emptyBody N) .zero

def savedPage (p b : Term n) := Term.binary Lists.append p (.binary .nodeCode b .zero)

def closedRoof (N p b c : Term n) :=
  let u := pair c (roofSpec b)
  let s := pair p b
  Term.ternary (Machine.closeBoard 0) (.ternary (Machine.enlargeCode 0) N s u)
    (.unary .leftCode (.ternary Machine.graph N s u)) (.ternary Machine.extras N s u)

def commitRoof (N p b c : Term n) :
    Proof Δ (.eq (addRoof N p b c) (pair (savedPage p b) (closedRoof N p b c))) := by
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases (pair p b)
    (Fin.cases (pair c (roofSpec b)) Fin.elim0))
  have st : Proof Δ (.eq (.app (.proj 1) xs) (pair p b)) := .equation (.proj 1 xs)
  have page := binaryComp Lists.append _ _ xs (left st)
    (binaryComp .nodeCode _ _ xs (right st) (numeralEquation xs 0))
  have same := unaryComp (Δ := Δ) .leftCode Machine.graph xs (.refl _)
  exact binaryComp .pairCode _ _ xs page (ternaryComp (Machine.closeBoard 0)
    (Machine.enlargeCode 0) _ Machine.extras xs (.refl _) same (.refl _))

def firstBody (N : Term n) := closedRoof (.unary .succ N) .zero (emptyBody N) .zero
def firstPages (N : Term n) := savedPage .zero (emptyBody N)

def seeded (N : Term n) := pair (savedPage (firstPages N) (firstBody N))
  (closedRoof (.unary .succ N) (firstPages N) (firstBody N) .one)

def seedEq (N : Term n) :
    Proof Δ (.eq (boards.beginAt N) (.unary .succ (seeded N))) := by
  let M := Term.unary .succ N
  refine initialPair N (pair (firstPages N) (firstBody N)) (seeded N) ?_ ?_
  · exact (roofBirth M .zero (emptyBody N) .zero).eqTrans
      (mapOne .succ (commitRoof M .zero (emptyBody N) .zero))
  · exact (roofBirth M (firstPages N) (firstBody N) .one).eqTrans
      (mapOne .succ (commitRoof M (firstPages N) (firstBody N) .one))

def seedLive (N : Term n) : Proof Δ (nonzeroTerm (boards.beginAt N)) :=
  liveEq (seedEq N).symmEq (.succNotZero _)

end Target

end TimeTravelZF.Inaccessible.Deduction
