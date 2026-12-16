import TimeTravelZF.TotalRead

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Env
open Script.Scan
variable {x y i t d : Term n}

/-- Expose the private body of sendCode for the PRA recursion equation.
Elaboration of sendFrozen checks definitional equality with the executable. -/
def sendStep : Program 3 :=
  let i : Program 3 := .proj 0
  let k : Program 3 := .proj 2
  let tag := leftCode.apply₁ (pred.apply₁ i)
  let p := rightCode.apply₁ (pred.apply₁ i)
  let x := leftCode.apply₁ p
  let y := rightCode.apply₁ p
  let get := fun v => readTable.apply₃ i (.proj 1) v
  let inc := fun v => add.apply₂ k v
  let both := pairCode.apply₂ (inc x)
    (pairCode.apply₂ (inc (leftCode.apply₁ y)) (rightCode.apply₁ y))
  nodeCode.apply₂ tag (ifLt tag (constNat 3 1) p
    (ifLt tag (constNat 3 2) (shiftSlots.apply₂ p k)
      (ifLt tag (constNat 3 3) (pairCode.apply₂ (get x) (get y))
        (ifLt tag (constNat 3 4) (pairCode.apply₂ (inc x) (get y))
          (ifLt tag (constNat 3 5) (pairCode.apply₂ x (get y)) both)))))

def frozen (j : Nat) (y t payload : Term n) :=
  Term.binary .nodeCode (.numeral j) (.binary .pairCode y (.binary .pairCode t payload))

def sendFrozen (j : Nat) (y t payload k : Term n) :
    Proof Δ (.eq (.binary sendCode (frozen (5+j) y t payload) k)
      (frozen (5+j) (.binary .add k y) (.binary .add k t) payload)) := by
  let addr := frozen (5+j) y t payload
  let xs := input addr (.binary (paramTable sendStep) addr k) k
  have i : Proof Δ (.eq (.app (.proj 0) xs) addr) := .equation (.proj 0 xs)
  have shift : Proof Δ (.eq (.app (.proj 2) xs) k) := .equation (.proj 2 xs)
  have tag := (firstEq i).eqTrans (headEq _ _)
  have p := (moreEq i).eqTrans (tailEq _ _)
  have a := (unaryComp .leftCode _ xs p).eqTrans (pairFields.left _ _)
  have b := (unaryComp .rightCode _ xs p).eqTrans (pairFields.right _ _)
  have c := (unaryComp .leftCode _ xs b).eqTrans (pairFields.left _ _)
  have rest := (unaryComp .rightCode _ xs b).eqTrans (pairFields.right _ _)
  have val := binaryComp .pairCode _ _ xs (binaryComp .add _ _ xs shift a)
    (binaryComp .pairCode _ _ xs (binaryComp .add _ _ xs shift c) rest)
  refine (courseEquation sendStep addr k).eqTrans ?_
  unfold sendStep
  refine binaryComp .nodeCode _ _ xs tag ?_
  have h (l m : Nat) (e : 5+j = l+m) :
      Proof Δ (.eq (.app (leftCode.apply₁ (pred.apply₁ (.proj 0))) xs) (.numeral (l+m))) := by
    rw [← e]
    exact tag
  exact skipLt 1 (4+j) _ (h _ _ (by omega))
    (skipLt 2 (3+j) _ (h _ _ (by omega))
      (skipLt 3 (2+j) _ (h _ _ (by omega))
        (skipLt 4 (1+j) _ (h _ _ (by omega)) (skipLt 5 j _ tag val))))

def sendSaved (y t w deps k : Term n) :
    Proof Δ (.eq (.binary sendCode (frozen 6 y t (.binary .pairCode w deps)) k)
      (frozen 6 (.binary .add k y) (.binary .add k t) (.binary .pairCode w deps))) :=
  sendFrozen 1 y t _ k

def sendSeal (y t a j payload k : Term n) :
    Proof Δ (.eq (.binary sendCode (frozen 5 y t (.binary .pairCode a (.binary .pairCode j payload))) k)
      (frozen 5 (.binary .add k y) (.binary .add k t) (.binary .pairCode a (.binary .pairCode j payload)))) :=
  sendFrozen 0 y t _ k

end TreeScan.Env

end TimeTravelZF.Aux.Replay.Numeric.Internal
