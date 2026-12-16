import TimeTravelZF.ReplaceFilter

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Replace
open Script.Scan Lowering ZF.Bisimulation Witness
open Source.Family (atom pairP uniqueP functionalP outputP imageP hitP boundP filterP)
open Source.Schema (selectP relationP prepend)
open Separate (Change lifting opening)
open Transfer (atMap)
local notation "C" => Source.Matrix.cons

variable {a b d k x y : Term n} {xs : Fin 2 → Term n}
variable {s p g u v f h : Program 2} {q : Program 3}
variable {c j l m : Nat} {σ : Nat → Nat}

open TriggerKeys (swapFirst)
def swapHead : Slot Δ swapFirst 0 0 0 1 := by
  let ys : Fin 2 → Term n := Fin.cases .zero (Fin.cases .zero Fin.elim0)
  refine (Rename.underZero _ _ _).eqTrans ?_
  unfold swapFirst
  exact takeZero (.proj 0) _ _ ys (.equation (.proj 0 ys)) (numeralEquation ys 1)

def swapNext : Slot Δ swapFirst 0 0 1 0 := by
  let ys : Fin 2 → Term n := Fin.cases .one (Fin.cases .zero Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) ys) .one) := .equation (.proj 0 ys)
  refine (Rename.underZero _ _ _).eqTrans ?_
  unfold swapFirst
  exact takeSucc (.proj 0) _ _ ys (i := .zero) e (takeLt 1 _ e (numeralEquation ys 0))

def swapTail (x : Term n) : Proof Δ (.eq (Fusion.action swapFirst 0 0 (.binary .add x (.numeral 3)))
    (.binary .add x (.numeral 4))) := by
  let z := Term.binary .add x (.numeral 3)
  let ys : Fin 2 → Term n := Fin.cases z (Fin.cases .zero Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) ys) z) := .equation (.proj 0 ys)
  have le := extendBound (Raise.pad (Δ := Δ) x 3) (Raise.numeralLe 2 3 (by decide))
  have diff := (binaryComp .sub _ _ ys (numeralEquation ys 2) e).eqTrans (Commute.boundZero le)
  refine (Rename.underZero _ _ _).eqTrans ?_
  unfold swapFirst
  exact takeSucc (.proj 0) _ _ ys (e.eqTrans (addSucc _ _))
    (takeZero _ _ _ ys diff ((unaryComp .succ _ ys e).eqTrans (addSucc x _).symmEq))

def swapped : Fusion.Scheme :=
  extend (Fusion.selectScheme 1 3 0 4 swapFirst 0 0 swapNext swapTail) 0 1 swapHead

def collectMatrix (sc : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (.unary (TriggerKeys.matrix swapFirst) (Pure.image (skipped a)))
      (rendered (atMap (relationP 1 0 4) a))) := by
  let ys : Fin 1 → Term n := Fin.cases (Pure.image (skipped a)) Fin.elim0
  have z := binaryComp (Δ := Δ) (formulaRename swapFirst) (.proj 0) (.zero 1) ys
    (.equation (.proj 0 ys)) (.equation (.zero ys))
  have eq := z.eqTrans ((Pure.renameFormula swapFirst .zero (skipScope sc)).symmEq.eqTrans
    (mapOne (Source.translate templates) (Fusion.full swapped rfl sc)))
  exact (unaryComp TriggerKeys.embedCode _ ys eq).eqTrans (renderOpen _).symmEq

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
