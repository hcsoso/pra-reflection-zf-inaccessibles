import TimeTravelZF.ReopenDescent

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

def shifted (b : Term n) := Reopen.liftedBody b (.unary .pred (existsCode b))
  (Rename.key (existsCode b) .zero)

def shiftExists (b : Term n) : Proof Δ (.eq (up (existsCode b)) (existsCode (shifted b))) :=
  (Rename.liftLaunch (existsCode b)).eqTrans (Rename.atExists liftIndex b _ _ (withinSelf _))

def reopenSource (sc : Proof Δ (fitsAt d b)) :
    Proof Δ (.eq (inst (shifted b) .zero) b) := by
  let e := existsCode b
  let k := Rename.key e .zero
  let u := shifted b
  have old := Rename.initial (Δ := Δ) e .zero
  have lt := bodySmaller (Δ := Δ) (.numeral 4) b
  have room : Reopen.Offset Δ b (.unary .pred e) k u (Rename.key u .zero) :=
    ⟨old.bind lt,Rename.initial _ _,(old.deeper lt).eqTrans
      (mapOne .succ ((zeroDepth e).eqTrans (zeroDepth u).symmEq)),pairFields.right _ _⟩
  exact (Rename.launch instantiateIndex u .zero).eqTrans (Reopen.uniform room sc)

def reopen (sc : Proof Δ (fitsAt d b)) :
    Proof Δ (.eq (Inst.result (rendered (shifted b)) .zero) (rendered b)) := by
  have scope : Proof Δ (fitsAt (.unary .succ d) (shifted b)) :=
    Lift.preserve Lift.ordinary (Rename.key (existsCode b) .zero)
      (prevAllowance (bodySmaller (.numeral 4) b)) sc
  exact (Commute.renameFormula instantiateIndex .zero scope).symmEq.eqTrans
    (mapOne (Source.render templates) (reopenSource sc))

def raisedEq (x y a b l : Term n) :
    Proof Δ (.eq (.app (Source.Matrix.ctxP.apply₂ Source.Matrix.liftedProblem Source.Matrix.child)
      (call x y a b l)) (raised x y a b)) := by
  let xs := call x y a b l
  have c := sourceEq (Δ := Δ) x y a b l
  have i := unaryComp .succ _ xs ((unaryComp .leftCode _ xs c).eqTrans (pairFields.left x y))
  have j := unaryComp .succ _ xs ((unaryComp .rightCode _ xs c).eqTrans (pairFields.right x y))
  have u := unaryComp formulaLift _ xs (firstFormula (Δ := Δ) x y a b l)
  have v := unaryComp formulaLift _ xs (secondFormula (Δ := Δ) x y a b l)
  have p := binaryComp .pairCode _ _ xs (binaryComp .pairCode _ _ xs i j)
    (binaryComp .pairCode _ _ xs u v)
  exact (binaryComp Source.Matrix.ctxP _ _ xs p (childEq x y a b l)).eqTrans
    (contextEq (.unary .succ x) (.unary .succ y) (up a) (up b) l)

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
