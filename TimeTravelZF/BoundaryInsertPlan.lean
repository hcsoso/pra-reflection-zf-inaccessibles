import TimeTravelZF.BoundaryCeilings
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}
namespace View
open Script.Scan TreeScan Target
open Source (cell)
variable {d r x y j g k m c u v : Term n}

namespace Insert
open Travel.Grid Travel.Birth

def instruction (x : Term n) := cell .one x
def spec (s x : Term n) := pair .zero (pair .zero (added (Travel.dots s) (below s) x))

def base (s m x : Term n) (ok : Proof Δ (Internal.lower (count s) (.unary .succ x))) :
    Proof Δ (.eq (.binary (Machine.basePlan 0) (matchingBoard s m) x)
      (.unary .succ (spec s x))) := by
  let d := Travel.dots s
  let r := pair (diagram s) (pair m (controls s))
  let xs : Fin 2 → Term n := Fin.cases (matchingBoard s m) (Fin.cases x Fin.elim0)
  have b : Proof Δ (.eq (.app (.proj 0) xs) (matchingBoard s m)) := .equation (.proj 0 xs)
  have idx : Proof Δ (.eq (.app (.proj 1) xs) x) := .equation (.proj 1 xs)
  have w := (unaryComp (Machine.width 0) _ xs b).eqTrans (width d r)
  have live := (binaryComp .sub _ _ xs w idx).eqTrans (.impElim (zeroCases _) (diffLive ok))
  have lvl := levelEq (Δ := Δ) (flatRaised d) r x
  have e := edgeEq (Δ := Δ) d (diagram s) (pair m (controls s)) x
  exact takeSucc _ _ _ xs live (unaryComp .succ _ xs
    (binaryComp .pairCode (Machine.level 0) _ xs lvl
      (binaryComp .pairCode _ (Machine.insertEdges 0) xs (numeralEquation xs 0) e)))

def plan (s m x : Term n) (ok : Proof Δ (Internal.lower (count s) (.unary .succ x))) :
    Proof Δ (.eq (.binary (Machine.plan 0) (matchingBoard s m) (instruction x))
      (.unary .succ (spec s x))) := by
  let xs : Fin 2 → Term n := Fin.cases (matchingBoard s m) (Fin.cases (instruction x) Fin.elim0)
  have pos := (Proof.equation (Δ := Δ) (.proj 1 xs)).eqTrans (nodeEq .one x)
  have raw := (unaryComp .pred _ xs pos).eqTrans (predSucc _)
  have tag := Target.left raw
  have data := Target.right raw
  have step := (binaryComp (Machine.basePlan 0) (.proj 0) _ xs (.equation (.proj 0 xs)) data).eqTrans
    (base s m x ok)
  exact takeSucc _ _ _ xs pos (takeSucc _ _ _ xs (i := .zero) tag (Orient.selectYes tag step))

def insertBoard (N p s m c x : Term n) :=
  finishBoard (.unary .succ N) p (raised (Travel.dots s)) (diagram s) m (controls s)
    c .zero (added (Travel.dots s) (below s) x)

def commit (N p s m c x : Term n) (ok : Proof Δ (Internal.lower (count s) (.unary .succ x))) :
    Proof Δ (.eq (Target.birth (.unary .succ N) (pair p (matchingBoard s m)) c (instruction x))
      (.unary .succ (pair (savedPage p (matchingBoard s m)) (insertBoard N p s m c x)))) := by
  let b := matchingBoard s m
  let xs : Fin 3 → Term n := Fin.cases (.unary .succ N) (Fin.cases (pair p b)
    (Fin.cases (pair c (spec s x)) Fin.elim0))
  have st : Proof Δ (.eq (.app (.proj 1) xs) (pair p b)) := .equation (.proj 1 xs)
  have page := binaryComp Lists.append _ _ xs (Target.left st)
    (binaryComp .nodeCode _ _ xs (Target.right st) (numeralEquation xs 0))
  have eq := unaryComp (Δ := Δ) .leftCode Machine.graph xs (.refl _)
  have out := binaryComp .pairCode _ _ xs page (ternaryComp (Machine.closeBoard 0)
    (Machine.enlargeCode 0) _ Machine.extras xs (.refl _) eq (.refl _))
  exact (Target.execute (Machine.plan 0) (Machine.commitCode 0) _ _ _ _ _ _ (plan s m x ok)).eqTrans
    (mapOne .succ out)

def updateEq (N p s m c x : Term n) :
    let d := raised (Travel.dots s)
    Proof Δ (.eq (insertBoard N p s m c x)
      (Target.body (savedPage d (Target.stamp (.unary .succ N) p d .zero))
        (update s (.unary .succ x)) m (controls s))) := by
  let d := Travel.dots s
  have h := finishEq (Δ := Δ) (.unary .succ N) p (raised d) (diagram s) m (controls s)
    c .zero (added d (below s) x) .zero (flatRaised d) (.inr ⟨.inr (neOne (.refl _)),.refl _⟩)
  have e := Travel.Birth.updateEq (Δ := Δ) s (.unary .succ x)
  have graph := (mapThree Diagram.saturate (mapOne .succ (mappedSize liftDot d .zero))
    (.refl _) (.refl _)).eqTrans e.symmEq
  exact h.eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode graph
    (mapTwo .pairCode (nilRight _) (.refl _))))
end Insert
end View

end TimeTravelZF.Inaccessible.Deduction
