import TimeTravelZF.ReplaceMotion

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

open Program.Schema (repIndex)
def skipped (a : Term n) := atMap (relationP 0 1 3) a
def condition (a : Term n) :=
  existsCode (sourceJoin (joinCode 1 .zero (.numeral 2)) (skipped a))

def criterionEq (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (.eq (.app Source.Family.criterionP xs) (condition a)) :=
  fixedEq 4 (fixedEq 3 (binaryComp .pairCode _ _ xs (rawEq xs 0 2)
    (Transfer.slotsEq (relationP 0 1 3) e)))

def skipScope (sc : Proof Δ (fitsAt d a)) : Proof Δ (fitsAt (.unary .succ d) (skipped a)) :=
  liveEq (mapTwo scopedZF (Raise.addBump d 1) (Fusion.replacement 0 1 1 sc))
    (Raise.scope (Raise.repBound 0 1 1 (by decide) (by decide)) .zero sc)

def conditionScope (sc : Proof Δ (fitsAt (Ax.limit 8 k) a)) :
    Proof Δ (fitsAt (Ax.limit 7 (.unary .succ k)) (condition a)) := by
  have h := liveEq (mapTwo scopedZF (Raise.addBump k 2) (.refl _)) sc
  have mem := Raise.smallAtom (Δ := Δ) 1 (by decide) 0 2 2 (by decide) (by decide) k a
  let ys : Fin 1 → Term n := Fin.cases a Fin.elim0
  have eq := fixedEq 1 (binaryComp (Δ := Δ) .pairCode _ _ ys (numeralEquation ys 0) (numeralEquation ys 2))
  have body := formJoin (liveEq (mapTwo scopedZF (.refl _) eq) mem) (skipScope h)
  exact liveEq (mapTwo scopedZF (Raise.addBump (.unary .succ k) 1).symmEq (.refl _))
    (formExists body)

def addTwo : Change (selectP 0 3) 0 0 1 3 (ZF.push 0 (fun i => i+3)) where
  index := by
    intro n Γ i
    cases i with
    | zero => exact (Rename.underZero _ _ _).eqTrans (Fusion.head 0 3)
    | succ i =>
      exact (Rename.underZero _ _ _).eqTrans
        ((Fusion.tail 0 3 (.numeral i)).eqTrans (numeralSum i 3))
  tail := by
    intro n Γ x
    have e := addSucc (Δ := Γ) x .one
    exact (Rename.underZero _ _ _).eqTrans
      ((mapTwo (selectP 0 3) e (.refl _)).eqTrans ((Fusion.tail 0 3 _).eqTrans
        ((addAssoc _ _ _).eqTrans (mapTwo .add (.refl _) (numeralSum 1 3)))))

def filterBody (a : Term n) :=
  sourceJoin (joinCode 1 .zero (.numeral 4)) (atMap (relationP 0 1 5) a)

def underCriterion (sc : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (atMap (selectP 0 3) (condition a)) (existsCode (filterBody a))) := by
  let z := condition a
  let env := Rename.key z .zero
  let left := joinCode (n := n) 1 .zero (.numeral 2)
  let body := sourceJoin left (skipped a)
  have room := Rename.initial (Δ := Δ) z .zero
  have lt := bodySmaller (Δ := Δ) (.numeral 4) body
  have sub := room.bind lt
  have lev := (room.deeper lt).eqTrans (mapOne .succ (Compare.zeroDepth z))
  have dat : Proof Δ (.eq (.unary .rightCode env) .zero) := pairFields.right _ _
  have mem := (Rename.atAtom (selectP 0 3) 1 (by decide) .zero (.numeral 2) (.unary .pred z) env).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode
      (slotAt (addTwo.below.index 0) lev dat) (slotAt (addTwo.below.index 2) lev dat)))
  have matrix := Fusion.start (relation addTwo.below 0 1) sc
    (sub.below (rightSmaller _ _ _)) lev dat
  exact (Rename.launch _ _ _).eqTrans ((Rename.atExists _ _ _ _ room.fits).eqTrans
    (mapTwo .nodeCode (.refl _) ((Rename.atJoin _ _ _ _ _ sub.fits).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode mem matrix)))))

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
