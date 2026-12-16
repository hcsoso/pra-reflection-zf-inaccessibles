import TimeTravelZF.LowerFields

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Lowering Script.Scan

def lowerLeaf (u g : Term n) :
    let x := Stock.cellTerm .zero u g .zero .zero
    Proof Δ (.eq (lowered x) x) := by
  let x := Stock.cellTerm .zero u g .zero .zero
  have h := lowerFields (Δ := Δ) .zero u g .zero .zero
  have z := numeralEquation (Δ := Δ) (lowerArgs x) 0
  exact (lowerOpen x).eqTrans (takeLt 0 _ h.shape (buildCell 0 h.op h.ctx z z))

def lowerCut (a g l r : Term n) :
    Proof Δ (.eq (lowered (cutCell a g l r)) (cutCell a g (lowered l) (lowered r))) := by
  have h := lowerFields (Δ := Δ) (.numeral 3) (tagTerm 2 a) g l r
  exact (lowerOpen _).eqTrans (skipLt 1 2 _ h.shape (skipLt 2 1 _ h.shape
    (skipLt 3 0 _ h.shape (buildCell 3 h.op h.ctx h.left h.right))))

def lowerOne (u g l : Term n) :
    let x := Stock.cellTerm .one u g l .zero
    Proof Δ (.eq (lowered x) (.app (unaryP instructionP gammaP (readChild .leftCode))
      (lowerArgs x))) := by
  have h := lowerFields (Δ := Δ) .one u g l .zero
  exact (lowerOpen _).eqTrans (skipLt 1 0 _ h.shape (takeLt 1 _ h.shape (.refl _)))

def lowerNeg (a g l : Term n) :
    Proof Δ (.eq (lowered (unaryCell 5 a g l)) (lowerDouble a g (lowered l))) := by
  have h := lowerFields (Δ := Δ) .one (tagTerm 5 a) g l .zero
  exact (lowerOne _ _ _).eqTrans (lowerDoubleEq h.op h.ctx h.left)

def lowerPass (j : Nat) (small : j < 5) (a g l : Term n) :
    Proof Δ (.eq (lowered (unaryCell j a g l)) (unaryCell j a g (lowered l))) := by
  have h := lowerFields (Δ := Δ) .one (tagTerm j a) g l .zero
  have tag := (firstEq h.op).eqTrans (headEq (.numeral j) a)
  let d := 4 - j
  have sum : j + (d+1) = 5 := by unfold d; omega
  have pos := (binaryComp .sub _ _ _ (numeralEquation _ 5) tag).eqTrans
    ((mapTwo .sub (show Proof Δ (.eq (.numeral 5) (.binary .add (.numeral j) (.numeral (d+1)))) by
      have e := (numeralSum (Δ := Δ) j (d+1)).symmEq
      rw [sum] at e
      exact e) (.refl _)).eqTrans (cancelFirst _ _))
  exact (lowerOne _ _ _).eqTrans (takeSucc _ _ _ _ (i := .numeral d) pos
    (buildCell 1 h.op h.ctx h.left (numeralEquation _ 0)))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
