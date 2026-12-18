import TimeTravelZF.BoundaryInitial
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

namespace Target
open Script.Scan TreeScan TreeScan.Travel.Inputs.Archive
variable {d r x y j : Term n}

def levelTest : Program 2 :=
  ifZero.apply₃ (leftCode.apply₁ (.proj 0)) (constNat 2 1) (constNat 2 0)

def flat (d : Term n) := Entries.allAt levelTest d .zero

def levelTestEq (x : Term n) :
    Proof Δ (.eq (.binary levelTest x .zero) (.ternary .ifZero (.unary .leftCode x) .one .zero)) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases .zero Fin.elim0)
  exact ternaryComp .ifZero _ _ _ xs (unaryComp .leftCode (.proj 0) xs (.equation (.proj 0 xs)))
    (numeralEquation xs 1) (numeralEquation xs 0)

def flatNil : Proof Δ (flat .zero) := Entries.nil _ _

def flatEq (e : Proof Δ (.eq d t)) (ok : Proof Δ (flat d)) : Proof Δ (flat t) :=
  (mapTwo _ (mapOne Lists.size e.symmEq) (mapTwo .pairCode e.symmEq (.refl .zero))).eqTrans ok

def flatAdd (ok : Proof Δ (flat d)) (x : Term n) :
    Proof Δ (flat (savedPage d (pair .zero x))) := by
  have eq := (levelTestEq (Δ := Δ) (pair .zero x)).eqTrans
    ((mapThree .ifZero (pairFields.left _ _) (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
  exact flatEq (extendEq _ _) (Entries.append ok eq)

def levelRead (ok : Proof Δ (flat d)) (i : Term n) :
    Proof Δ (.eq (.unary .leftCode (.unary .pred (.binary Lists.lookup d i))) .zero) := by
  let k := Term.binary Lists.lookup d i
  refine casesOf (P := .eq k .zero) (Q := .eq k (.unary .succ (.unary .pred k))) (zeroCases k) ?_ ?_
  · have e : Proof (.eq k .zero :: Δ) (.eq k .zero) := assumeEq
    exact (mapOne .leftCode ((mapOne .pred e).eqTrans predZero)).eqTrans leftZero
  · let P := Formula.eq k (.unary .succ (.unary .pred k))
    have h := Entries.get (i := i) (x := .unary .pred k) (PRA.under P ok) assumeEq
    exact needZero (liveEq (h.symmEq.eqTrans (levelTestEq _)) (.succNotZero _))

def levelEq (ok : Proof Δ (flat d)) (r i : Term n) :
    Proof Δ (.eq (.binary (Machine.level 0) (pair d r) i) .zero) := by
  let xs : Fin 2 → Term n := Fin.cases (pair d r) (Fin.cases i Fin.elim0)
  have board : Proof Δ (.eq (.app (.proj 0) xs) (pair d r)) := .equation (.proj 0 xs)
  have idx : Proof Δ (.eq (.app (.proj 1) xs) i) := .equation (.proj 1 xs)
  have z := numeralEquation (Δ := Δ) xs 0
  have test := (binaryComp .sub _ _ xs z idx).eqTrans (zeroSub i)
  have offset := (binaryComp .sub _ _ xs idx z).eqTrans (subZero i)
  have val : Proof Δ (.eq (.app (Machine.ordinary 0) xs) (.binary Lists.lookup d i)) :=
    takeZero _ _ _ xs test (binaryComp Lists.lookup _ _ xs (left board) offset)
  exact takeZero _ _ _ xs test
    ((unaryComp .leftCode _ xs (unaryComp .pred _ xs val)).eqTrans (levelRead ok i))

def widthEq (d r : Term n) :
    Proof Δ (.eq (.unary (Machine.width 0) (pair d r)) (.unary Lists.size d)) := by
  let xs : Fin 1 → Term n := Fin.cases (pair d r) Fin.elim0
  exact (binaryComp .add _ _ xs (numeralEquation xs 0)
    (unaryComp Lists.size .leftCode xs (pairFields.left _ _))).eqTrans (zeroAdd _)
end Target

end TimeTravelZF.Inaccessible.Deduction
