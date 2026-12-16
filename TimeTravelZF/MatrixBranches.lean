import TimeTravelZF.MatrixState

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

variable {m i j : Term n} (pos : Position Δ x y m r i j)
include pos

def atEq (a b : Term n) :
    Proof Δ (.eq (entry (tagTerm 0 a) (tagTerm 0 b) r (key x y m))
      (.binary Source.Matrix.casesP.eqP (state i j (tagTerm 0 a) (tagTerm 0 b))
        .zero)) := by
  let u := (tagTerm 0 a)
  let v := (tagTerm 0 b)
  let k := key x y m
  let xs := args u v r k
  have tag := top (Δ := Δ) 0 a v r k
  refine (courseEquation step (key u v r) k).eqTrans ?_
  unfold step Source.Matrix.stepP
  exact (takeLt 0 _ tag
    (binaryComp Source.Matrix.casesP.eqP _ _ xs (stateEq pos u v) (numeralEquation xs 0)))

def atMem (a b : Term n) :
    Proof Δ (.eq (entry (tagTerm 1 a) (tagTerm 1 b) r (key x y m))
      (.binary Source.Matrix.casesP.memP (state i j (tagTerm 1 a) (tagTerm 1 b))
        .zero)) := by
  let u := (tagTerm 1 a)
  let v := (tagTerm 1 b)
  let k := key x y m
  let xs := args u v r k
  have tag := top (Δ := Δ) 1 a v r k
  refine (courseEquation step (key u v r) k).eqTrans ?_
  unfold step Source.Matrix.stepP
  exact (skipLt 1 0 _ tag (takeLt 1 _ tag
    (binaryComp Source.Matrix.casesP.memP _ _ xs (stateEq pos u v) (numeralEquation xs 0))))

def atNeg (a b : Term n)
    (fit : Proof Δ (Internal.lower r (.binary .pairCode (tagTerm 2 a) (tagTerm 2 b)))) :
    Proof Δ (.eq (entry (tagTerm 2 a) (tagTerm 2 b) r (key x y m))
      (.binary Source.Matrix.casesP.negP (state i j (tagTerm 2 a) (tagTerm 2 b))
        (entry b a r (key x y m)))) := by
  let u := (tagTerm 2 a)
  let v := (tagTerm 2 b)
  let k := key x y m
  let xs := args u v r k
  have tag := top (Δ := Δ) 2 a v r k
  have child := read (payloadR 2 u b r k) (payloadL 2 a v r k) (allowance u v r k)
    (sameLevel fit (reversed (bodySmaller _ _) (bodySmaller _ _)))
  refine (courseEquation step (key u v r) k).eqTrans ?_
  unfold step Source.Matrix.stepP
  exact (skipLt 1 1 _ tag (skipLt 2 0 _ tag (takeLt 2 _ tag
    (binaryComp Source.Matrix.casesP.negP _ _ xs (stateEq pos u v) child))))

def atJoin (a b c d : Term n)
    (fit : Proof Δ (Internal.lower r (.binary .pairCode (sourceJoin a c) (sourceJoin b d)))) :
    Proof Δ (.eq (entry (sourceJoin a c) (sourceJoin b d) r (key x y m))
      (.binary Source.Matrix.casesP.conjP (state i j (sourceJoin a c) (sourceJoin b d))
        (.binary .pairCode (entry a b r (key x y m)) (entry c d r (key x y m))))) := by
  let u := (sourceJoin a c)
  let v := (sourceJoin b d)
  let k := key x y m
  let xs := args u v r k
  have tag := top (Δ := Δ) 3 (.binary .pairCode a c) v r k
  have l := payloadL (Δ := Δ) 3 (.binary .pairCode a c) v r k
  have h := payloadR (Δ := Δ) 3 u (.binary .pairCode b d) r k
  have childL := read ((unaryComp .leftCode _ xs l).eqTrans (pairFields.left _ _))
    ((unaryComp .leftCode _ xs h).eqTrans (pairFields.left _ _)) (allowance u v r k)
    (sameLevel fit (smaller (leftSmaller _ _ _) (leftSmaller _ _ _)))
  have childR := read ((unaryComp .rightCode _ xs l).eqTrans (pairFields.right _ _))
    ((unaryComp .rightCode _ xs h).eqTrans (pairFields.right _ _)) (allowance u v r k)
    (sameLevel fit (smaller (rightSmaller _ _ _) (rightSmaller _ _ _)))
  refine (courseEquation step (key u v r) k).eqTrans ?_
  unfold step Source.Matrix.stepP
  exact (skipLt 1 2 _ tag (skipLt 2 1 _ tag (skipLt 3 0 _ tag (takeLt 3 _ tag
    (binaryComp Source.Matrix.casesP.conjP _ _ xs (stateEq pos u v) (binaryComp .pairCode _ _ xs childL childR))))))

def atExists (a b : Term n)
    (fit : Proof Δ (Internal.lower r (.binary .pairCode (tagTerm 4 a) (tagTerm 4 b)))) :
    Proof Δ (.eq (entry (tagTerm 4 a) (tagTerm 4 b) r (key x y m))
      (.binary Source.Matrix.casesP.exP (state i j (tagTerm 4 a) (tagTerm 4 b))
        (entry a b (.unary .pred r) (key x y m)))) := by
  let u := (tagTerm 4 a)
  let v := (tagTerm 4 b)
  let k := key x y m
  let xs := args u v r k
  have tag := top (Δ := Δ) 4 a v r k
  have child := read (payloadL 4 a v r k) (payloadR 4 u b r k)
    (unaryComp .pred _ xs (allowance u v r k))
    (underBinder fit (smaller (bodySmaller _ _) (bodySmaller _ _)))
  refine (courseEquation step (key u v r) k).eqTrans ?_
  unfold step Source.Matrix.stepP
  exact (skipLt 1 3 _ tag (skipLt 2 2 _ tag (skipLt 3 1 _ tag (skipLt 4 0 _ tag
    (binaryComp Source.Matrix.casesP.exP _ _ xs (stateEq pos u v) child)))))

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
