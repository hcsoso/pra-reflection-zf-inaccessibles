import TimeTravelZF.BoundaryViewStep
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

def roofRead (d r i : Term n) :
    Proof Δ (.eq (.binary (Machine.roof 0) (pair d r) i)
      (Travel.fst (Travel.snd (.unary .pred (.binary Lists.lookup d i))))) := by
  let xs : Fin 2 → Term n := Fin.cases (pair d r) (Fin.cases i Fin.elim0)
  have b : Proof Δ (.eq (.app (.proj 0) xs) (pair d r)) := .equation (.proj 0 xs)
  have idx : Proof Δ (.eq (.app (.proj 1) xs) i) := .equation (.proj 1 xs)
  have z := numeralEquation (Δ := Δ) xs 0
  have test := (binaryComp .sub _ _ xs z idx).eqTrans (zeroSub i)
  have off := (binaryComp .sub _ _ xs idx z).eqTrans (subZero i)
  have val : Proof Δ (.eq (.app (Machine.ordinary 0) xs) (.binary Lists.lookup d i)) :=
    takeZero _ _ _ xs test (binaryComp Lists.lookup _ _ xs (Target.left b) off)
  have no := neOne (takeZero _ (constNat 2 0) (constNat 2 1) xs test z)
  exact Orient.selectNo no (unaryComp .leftCode _ xs
    (unaryComp .rightCode _ xs (unaryComp .pred _ xs val)))

def lookupEmpty (h : Proof Δ (.eq (Travel.drop i d) .zero)) :
    Proof Δ (.eq (.binary Lists.lookup d i) .zero) :=
  (lookupOpen d i).eqTrans ((mapThree .ifZero h (.refl _) (.refl _)).eqTrans (zeroBranch _ _))

def matchFlag (d r i : Term n) :
    Proof Δ (.eq (.binary (Machine.roof 0) (pair (raised d) r) i)
      (.unary roofFlag (.binary Lists.lookup d i))) := by
  let xs : Fin 1 → Term n := Fin.cases (.binary Lists.lookup d i) Fin.elim0
  refine (roofRead _ _ _).eqTrans ?_
  refine Env.onList (Travel.drop i d) ?_ ?_
  · let P := Formula.eq (Travel.drop i d) .zero
    have e : Proof (P :: Δ) P := assumeEq
    have z := lookupEmpty (d := raised d) (i := i)
      ((Travel.dropMapped liftDot d .zero i).eqTrans
        ((mapTwo (Lists.transform liftDot) e (.refl _)).eqTrans (Travel.mappedNil _ _)))
    have a := (mapOne .pred z).eqTrans predZero
    have l := (mapOne .leftCode ((mapOne .rightCode a).eqTrans rightZero)).eqTrans leftZero
    have f := (Proof.equation (.proj 0 xs)).eqTrans (lookupEmpty (i := i) (d := d) e)
    exact l.eqTrans (takeZero _ (.zero 1) _ xs f (.equation (.zero _))).symmEq
  · let P := nonzeroTerm (Travel.drop i d)
    have h : Proof (P :: Δ) P := .logical (.premise .zero)
    have hit := Travel.cellSlot (a := d) (j := i) (PairRange.nonempty h).symmEq
    have v := Travel.mappedSlot liftDot .zero hit
    have dot := ((mapOne .pred v).eqTrans (predSucc _)).eqTrans (liftAny _)
    have l := (mapOne .leftCode ((mapOne .rightCode dot).eqTrans (pairFields.right _ _))).eqTrans
      (pairFields.left _ _)
    have f := (Proof.equation (.proj 0 xs)).eqTrans hit
    exact l.eqTrans (takeSucc _ (.zero 1) _ xs f
      (unaryComp .leftCode _ xs ((unaryComp .pred _ xs f).eqTrans (predSucc _)))).symmEq

def andEq {xs ys : Fin 2 → Term n} {l r f g : Program 2}
    (a : Proof Δ (.eq (.app l xs) (.app r ys))) (b : Proof Δ (.eq (.app f xs) (.app g ys))) :
    Proof Δ (.eq (.app (andP l f) xs) (.app (andP r g) ys)) := by
  let P := Formula.eq (.app r ys) .one
  refine Orient.split P ?_ ?_
  · have h : Proof (P :: Δ) P := assumeEq
    exact (Orient.selectYes ((PRA.under _ a).eqTrans h) (PRA.under _ b)).eqTrans
      (Orient.selectYes h (.refl _)).symmEq
  · have h : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
    exact (Orient.selectNo (appNe (PRA.under _ a) h) (numeralEquation xs 0)).eqTrans
      (Orient.selectNo h (numeralEquation ys 0)).symmEq

def argNew (d r x : Term n) := pair (pair (raised d) r) x
def argOld (d r x : Term n) := pair d (pair (Travel.snd (Travel.fst r)) x)

def topEq (d r x i : Term n) :
    Proof Δ (.eq (.binary (Machine.topTest 0) i (argNew d r x))
      (.binary above i (argOld d r x))) := by
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (argNew d r x) Fin.elim0)
  let ys : Fin 2 → Term n := Fin.cases i (Fin.cases (argOld d r x) Fin.elim0)
  have a : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have b : Proof Δ (.eq (.app (.proj 1) xs) (argNew d r x)) := .equation (.proj 1 xs)
  have u : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have v : Proof Δ (.eq (.app (.proj 1) ys) (argOld d r x)) := .equation (.proj 1 ys)
  have q := Target.right v
  have l := (binaryComp (Machine.roof 0) _ _ xs (Target.left b) a).eqTrans (matchFlag d r i)
  have f := unaryComp roofFlag _ ys (binaryComp Lists.lookup _ _ ys (Target.left v) u)
  have down := unaryComp .rightCode _ xs (unaryComp .leftCode _ xs (Target.right (Target.left b)))
  have e := binaryComp Lists.member _ _ xs down (binaryComp .pairCode _ _ xs (Target.right b) a)
  have h := binaryComp Lists.member _ _ ys (Target.left q)
    (binaryComp .pairCode _ _ ys (Target.right q) u)
  exact andEq (l.eqTrans f.symmEq) (e.eqTrans h.symmEq)
end Insert
end View

end TimeTravelZF.Inaccessible.Deduction
