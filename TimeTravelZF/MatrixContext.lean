import TimeTravelZF.MatrixBranches

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

def call (x y a b t : Term n) : Fin 2 → Term n :=
  Fin.cases (state x y a b) (Fin.cases t Fin.elim0)

variable (x y a b t : Term n)

def requestEq : Proof Δ (.eq (.app (.proj 0) (call x y a b t)) (state x y a b)) :=
  .equation (.proj 0 _)

def childEq : Proof Δ (.eq (.app Source.Matrix.child (call x y a b t)) t) :=
  .equation (.proj 1 _)

def sourceEq : Proof Δ (.eq (.app Source.Matrix.source (call x y a b t)) (.binary .pairCode x y)) :=
  (unaryComp .leftCode _ _ (requestEq x y a b t)).eqTrans (pairFields.left _ _)

def formulasEq :
    Proof Δ (.eq (.app Source.Matrix.formulas (call x y a b t)) (.binary .pairCode a b)) :=
  (unaryComp .rightCode _ _ (requestEq x y a b t)).eqTrans (pairFields.right _ _)

def firstFormula : Proof Δ (.eq (.app Source.Matrix.first (call x y a b t)) a) :=
  (unaryComp .leftCode _ _ (formulasEq x y a b t)).eqTrans (pairFields.left _ _)

def secondFormula : Proof Δ (.eq (.app Source.Matrix.second (call x y a b t)) b) :=
  (unaryComp .rightCode _ _ (formulasEq x y a b t)).eqTrans (pairFields.right _ _)

def contextEq : Proof Δ (.eq (.app Source.Matrix.ctxP (call x y a b t)) (triple x y a b)) := by
  let xs := call x y a b t
  have eq := unaryComp (Δ := Δ) (Source.render templates) _ xs (fixedEq 0 (sourceEq x y a b t))
  have pos := unaryComp (Δ := Δ) (Source.render templates) _ xs (firstFormula x y a b t)
  have neg := fixedEq 8 (unaryComp (Δ := Δ) (Source.render templates) _ xs (secondFormula x y a b t))
  exact binaryComp .nodeCode _ _ xs eq (binaryComp .nodeCode _ _ xs pos
    (binaryComp .nodeCode _ _ xs neg (numeralEquation xs 0)))

def atomic (f : Program 2) (i : Nat) :
    Proof Δ (.eq (.binary (Source.Matrix.atomicCase f) (state x y (tagTerm i a) (tagTerm i b)) t)
      (.binary f (.binary .pairCode a b) (triple x y (tagTerm i a) (tagTerm i b)))) := by
  let xs := call x y (tagTerm i a) (tagTerm i b) t
  have l := (moreEq (firstFormula (Δ := Δ) x y (tagTerm i a) (tagTerm i b) t)).eqTrans (tailEq _ _)
  have h := (moreEq (secondFormula (Δ := Δ) x y (tagTerm i a) (tagTerm i b) t)).eqTrans (tailEq _ _)
  exact binaryComp f _ _ xs (binaryComp .pairCode _ _ xs l h) (contextEq _ _ _ _ _)

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
