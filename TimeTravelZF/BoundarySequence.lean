import TimeTravelZF.BoundaryInsertStep
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}

def change (u : Proof Δ (.eq a b)) (v : Proof Δ (.eq s t)) (h : Proof Δ (frame rel N p b c t)) :
    Proof Δ (frame rel N p a c s) := by
  have e := mapTwo (Lists.fold Machine.beginBatch (Machine.stepBatch (Machine.birthCode 0)))
    u (.refl (Target.pair (.unary .succ N) p))
  exact frameOf (e.eqTrans (.conjLeft h))
    ((mapThree rel (.refl _) (mapOne .succ v) (.refl _)).eqTrans (.conjRight h))

def firstBase (x d : Term n) :
    Proof Δ (.eq (.ternary baseCode .zero x d) x) := by
  let xs : Fin 3 → Term n := Fin.cases .zero (Fin.cases x (Fin.cases d Fin.elim0))
  exact takeZero (.proj 0) (.proj 1) _ xs (.equation (.proj 0 xs)) (.equation (.proj 1 xs))

def laterBase (k x d : Term n) :
    Proof Δ (.eq (.ternary baseCode (.unary .succ k) x d) (.binary .add d k)) := by
  let xs : Fin 3 → Term n := Fin.cases (.unary .succ k) (Fin.cases x (Fin.cases d Fin.elim0))
  have e : Proof Δ (.eq (.app (.proj 0) xs) (.unary .succ k)) := .equation (.proj 0 xs)
  exact takeSucc _ _ _ xs e (binaryComp .add (.proj 2) _ xs (.equation (.proj 2 xs))
    ((unaryComp .pred _ xs e).eqTrans (predSucc _)))

def instructions (s x k : Term n) := Term.ternary insCode k x (count s)
def source (N s x k : Term n) := ins N (Target.pair s x) k

def insStepCode : Program 4 :=
  nodeCode.apply₂ (nodeCode.apply₂ (constNat 4 1)
    (baseCode.apply₃ (.proj 0) (.proj 2) (.proj 3))) (.proj 1)

def nilEq (s x : Term n) : Proof Δ (.eq (instructions s x .zero) .zero) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases (count s) Fin.elim0)
  exact (Proof.equation (.recZero (.zero 2) insStepCode xs)).eqTrans (.equation (.zero _))

def nextEq (s x k : Term n) {u : Term n}
    (e : Proof Δ (.eq (.ternary baseCode k x (count s)) u)) :
    Proof Δ (.eq (instructions s x (.unary .succ k))
      (.binary .nodeCode (View.Insert.instruction u) (instructions s x k))) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases (count s) Fin.elim0)
  let ys : Fin 4 → Term n := Fin.cases k (Fin.cases (instructions s x k) xs)
  have a := (ternaryComp baseCode (.proj 0) (.proj 2) (.proj 3) ys
    (.equation (.proj 0 ys)) (.equation (.proj 2 ys)) (.equation (.proj 3 ys))).eqTrans e
  exact (Proof.equation (.recSucc (.zero 2) insStepCode xs k)).eqTrans
    (binaryComp .nodeCode _ (.proj 1) ys (binaryComp .nodeCode _ _ ys (numeralEquation ys 1) a)
      (.equation (.proj 1 ys)))

def sourceZero (N s x : Term n) : Proof Δ (.eq (source N s x .zero) s) :=
  (insZero _ _).eqTrans (pairFields.left _ _)

def firstSlot (N s x : Term n) :
    Proof Δ (.eq (baseAt N (Target.pair s x) .zero) (.unary .succ x)) := by
  let ys : Fin 2 → Term n := Fin.cases (Target.pair s x) (Fin.cases N Fin.elim0)
  have e : Proof Δ (.eq (acc N (Target.pair s x) .zero) (Target.pair s x)) :=
    (Proof.equation (.recZero (.proj 0) (insStep.apply₂ (.proj 1) (.proj 3)) ys)).eqTrans
      (.equation (.proj 0 ys))
  exact mapOne .succ ((mapOne .rightCode e).eqTrans (pairFields.right _ _))

def laterSlot (N s x k : Term n) :
    Proof Δ (.eq (baseAt N (Target.pair s x) (.unary .succ k))
      (.unary .succ (count (source N s x k)))) :=
  mapOne .succ ((mapOne .rightCode (accNext _ _ _)).eqTrans (pairFields.right _ _))

def baseOK (N s x k : Term n) :
    Proof Δ (Internal.lower (count (source N s x (.unary .succ k)))
      (.unary .succ (count (source N s x k)))) := by
  have e := (mapOne Lists.size (mapOne .leftCode (mapOne .rightCode
    (insNext (Δ := Δ) N (Target.pair s x) k)))).eqTrans (countNext _ _ _)
  exact fitOfGap ((addZero _).eqTrans e.symmEq)

def insStart (L : BirthRules rel) (x : Term n)
    (h : Proof Δ (related rel N s p)) (ok : Proof Δ (Internal.lower (count s) (.unary .succ x))) :
    Proof Δ (frame rel N p (instructions s x .one) .one (source N s x .one)) := by
  have init := begin h
  have state := (insNext (Δ := Δ) N (Target.pair s x) .zero).eqTrans
    (mapThree Program.birth (.refl _) (sourceZero N s x) (firstSlot N s x))
  have prev := change (nilEq s x) (.refl _) init
  have move := L.insert N s _ .zero x (.conjRight prev) ok
  exact change (nextEq s x .zero (firstBase _ _)) state (advance prev move)

def insAdvance (L : BirthRules rel)
    (h : Proof Δ (frame rel N p (instructions s x (.unary .succ k)) .one
      (source N s x (.unary .succ k)))) :
    Proof Δ (frame rel N p (instructions s x (.unary .succ (.unary .succ k))) .one
      (source N s x (.unary .succ (.unary .succ k)))) := by
  have len := growIns.widthEq k (sourceZero (Δ := Δ) N s x)
  have base := (laterBase (Δ := Δ) k x (count s)).eqTrans len.symmEq
  have state := (insNext (Δ := Δ) N (Target.pair s x) (.unary .succ k)).eqTrans
    (mapThree Program.birth (.refl _) (.refl _) (laterSlot N s x k))
  have move := L.insert N _ _ .one _ (.conjRight h) (baseOK N s x k)
  exact change (nextEq s x _ base) state (advance h move)

end TimeTravelZF.Inaccessible.Deduction.Sequence
