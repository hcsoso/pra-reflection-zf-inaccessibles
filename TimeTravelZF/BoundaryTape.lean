import TimeTravelZF.BoundaryDispatch
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Zero.PR Script.Scan

def address (a : Term n) :=
  let r := Term.unary .rightCode a
  Term.binary .pairCode (.unary .leftCode a)
    (.binary .pairCode (.unary .leftCode r) (.unary .rightCode (.unary .rightCode r)))

def Action.push (c : Action) (a b : Term n) :=
  Term.binary .nodeCode (.binary .nodeCode c.tag a) b

def tripTapeEq (a : Term n) :
    Proof Δ (.eq (.unary tripTape a) (Action.travel.push (address a) .zero)) := by
  let xs : Fin 1 → Term n := Fin.cases a Fin.elim0
  have e : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 xs)
  have r := unaryComp .rightCode _ xs e
  have addr := binaryComp .pairCode _ _ xs (unaryComp .leftCode _ xs e)
    (binaryComp .pairCode _ _ xs (unaryComp .leftCode _ xs r)
      (unaryComp .rightCode _ xs (unaryComp .rightCode _ xs r)))
  exact binaryComp .nodeCode _ _ xs (binaryComp .nodeCode _ _ xs (numeralEquation xs 2) addr)
    (numeralEquation xs 0)

def lengthOfBoard (s : Term n) :=
  Term.unary Lists.size (.unary .leftCode (.unary .rightCode s))

def counterOf (s : Term n) :=
  Term.unary .leftCode (.unary .rightCode (.unary .rightCode (.unary .rightCode s)))

def batchAt (s a : Term n) :=
  Term.binary Lists.append (.unary roofsCode (.unary .rightCode a))
    (.ternary insCode (.unary .rightCode a) (.unary .leftCode a) (lengthOfBoard s))

def drawCodeEq (s a : Term n) :
    Proof Δ (.eq (.ternary drawCode (.unary .rightCode a) (.unary .leftCode a) (lengthOfBoard s))
      (.binary .nodeCode .zero (batchAt s a))) := by
  let xs : Fin 3 → Term n := Fin.cases (.unary .rightCode a)
    (Fin.cases (.unary .leftCode a) (Fin.cases (lengthOfBoard s) Fin.elim0))
  exact binaryComp .nodeCode _ _ xs (numeralEquation xs 0)
    (binaryComp Lists.append _ insCode xs (unaryComp roofsCode (.proj 0) xs (.equation (.proj 0 xs)))
      (.refl _))

def descent (a : Term n) := Action.descend.push (.unary .leftCode a) .zero

def drawTapeEq (s a b : Term n)
    (branch : (Proof Δ (.eq (counterOf s) .one) × Proof Δ (.eq (descent a) b)) ⊕
      (Proof Δ (Formula.eq (counterOf s) .one).neg × Proof Δ (.eq .zero b))) :
    Proof Δ (.eq (.binary drawTape s a) (Action.draw.push (batchAt s a) b)) := by
  let xs : Fin 2 → Term n := Fin.cases s (Fin.cases a Fin.elim0)
  let board := rightCode.apply₁ (.proj 0 : Program 2)
  let c := leftCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ board))
  let d := nodeCode.apply₂ (constNat 2 1) (leftCode.apply₁ (.proj 1))
  let z := constNat 2 0
  have e : Proof Δ (.eq (.app (.proj 1) xs) a) := .equation (.proj 1 xs)
  have g : Proof Δ (.eq (.app board xs) (.unary .rightCode s)) :=
    unaryComp .rightCode (.proj 0) xs (.equation (.proj 0 xs))
  have counter : Proof Δ (.eq (.app c xs) (counterOf s)) :=
    unaryComp .leftCode _ xs (unaryComp .rightCode _ xs (unaryComp .rightCode _ xs g))
  have x := unaryComp .leftCode _ xs e
  have head := (ternaryComp drawCode _ _ _ xs (unaryComp .rightCode _ xs e) x
    (unaryComp Lists.size _ xs (unaryComp .leftCode _ xs g))).eqTrans (drawCodeEq s a)
  refine binaryComp .nodeCode _ (ifOne c (nodeCode.apply₂ d z) z) xs head ?_
  cases branch with
  | inl h =>
    exact TreeScan.Orient.selectYes (counter.eqTrans h.1)
      ((binaryComp .nodeCode _ _ xs (binaryComp .nodeCode _ _ xs (numeralEquation xs 1) x)
        (numeralEquation xs 0)).eqTrans h.2)
  | inr h =>
    have ne : Proof Δ (Formula.eq (.app c xs) .one).neg :=
      .impIntro (.impElim (PRA.under _ h.1) ((PRA.under _ counter.symmEq).eqTrans assumeEq))
    exact TreeScan.Orient.selectNo ne ((numeralEquation xs 0).eqTrans h.2)

end TimeTravelZF.Inaccessible.Deduction
