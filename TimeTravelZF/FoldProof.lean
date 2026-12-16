import TimeTravelZF.PairDeductions

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

/- Lists use the right coordinate for the tail, whereas history replay
uses the left coordinate for the preceding history. -/
def rightGap (x y : Term n) :=
  Term.ternary .ifZero (.binary .sub y x) (.binary .add (sq x) x)
    (.binary .add (.binary .mul y (.unary .pred y)) x)

def nodeRightGap (x y : Term n) : Proof Δ (.eq (.binary .nodeCode x y)
    (.binary .add (rightGap x y) (.unary .succ y))) := by
  have e := (mapTwo .add (sqExtra (Δ := Δ) y).symmEq (.refl x)).eqTrans (swapLast _ _ _)
  exact (nodeEq x y).eqTrans ((mapOne .succ ((pairOpen x y).eqTrans
    ((mapThree .ifZero (.refl _) (.refl _) e).eqTrans (selectAdd _ _ _ _)))).eqTrans
    (addSucc _ _).symmEq)

def recoverRight (x y : Term n) :
    let i := Term.binary .nodeCode x y
    Proof Δ (.eq (.binary .sub i (.binary .sub i (.unary .succ y))) (.unary .succ y)) := by
  have e := nodeRightGap (Δ := Δ) x y
  have dist := (mapTwo .sub e (.refl (.unary .succ y))).eqTrans (cancelAdd _ _)
  exact (mapTwo .sub (e.eqTrans (addComm _ _)) dist).eqTrans (cancelAdd _ _)

def readTail (f : Program 3) (x y p : Term n) :
    let i := Term.binary .nodeCode x y
    Proof Δ (.eq (.ternary .readTable i (.binary (paramTable f) i p) y)
      (.binary (paramCourse f) y p)) := by
  let i := Term.binary .nodeCode x y
  have t := (pairFields.backTable (Δ := Δ) f i (.binary .sub i (.unary .succ y)) p).eqTrans
    ((mapTwo (paramTable f) (recoverRight x y) (.refl p)).eqTrans (tableSucc f y p))
  exact (readOpen _ _ _).eqTrans ((mapOne headP t).eqTrans (pairFields.headNode _ _))

def foldStep (b : Program 1) (f : Program 3) : Program 3 :=
  let i : Program 3 := .proj 0
  let p : Program 3 := .proj 2
  let off := pred.apply₁ i
  let prev := readTable.apply₃ i (.proj 1) (rightCode.apply₁ off)
  ifZero.apply₃ i (b.apply₁ p) (f.apply₃ (leftCode.apply₁ off) prev p)

def foldNil (b : Program 1) (f : Program 3) (p : Term n) :
    Proof Δ (.eq (.binary (Lists.fold b f) .zero p) (.unary b p)) := by
  let t := Term.binary (paramTable (foldStep b f)) .zero p
  let xs : Fin 3 → Term n := Fin.cases .zero (Fin.cases t (Fin.cases p Fin.elim0))
  refine (courseEquation (foldStep b f) .zero p).eqTrans ?_
  unfold foldStep
  exact takeZero (.proj 0) _ _ xs (.equation (.proj 0 xs))
    (unaryComp b (.proj 2) xs (.equation (.proj 2 xs)))

def foldCons (b : Program 1) (f : Program 3) (x y p : Term n) :
    Proof Δ (.eq (.binary (Lists.fold b f) (.binary .nodeCode x y) p)
      (.ternary f x (.binary (Lists.fold b f) y p) p)) := by
  let i := Term.binary .nodeCode x y
  let t := Term.binary (paramTable (foldStep b f)) i p
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases t (Fin.cases p Fin.elim0))
  let off := pred.apply₁ (.proj 0 : Program 3)
  have hi : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have hp := (unaryComp .pred _ xs hi).eqTrans
    ((mapOne .pred (nodeEq x y)).eqTrans (predSucc _))
  have hx := (unaryComp .leftCode off xs hp).eqTrans (pairFields.left x y)
  have hy := (unaryComp .rightCode off xs hp).eqTrans (pairFields.right x y)
  have state := (ternaryComp .readTable _ (.proj 1) _ xs hi (.equation (.proj 1 xs)) hy).eqTrans
    (readTail (foldStep b f) x y p)
  refine (courseEquation (foldStep b f) i p).eqTrans ?_
  exact takeSucc _ (b.apply₁ (.proj 2)) _ xs (hi.eqTrans (nodeEq x y))
    (ternaryComp f _ _ (.proj 2) xs hx state (.equation (.proj 2 xs)))

end TimeTravelZF.Aux.Replay.Numeric.Internal
