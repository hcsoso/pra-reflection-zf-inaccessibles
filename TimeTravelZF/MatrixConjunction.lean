import TimeTravelZF.MatrixNegative

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

variable {c : Term n} {xs : Fin 2 → Term n} {u v w z f p t : Program 2}

def together (h : Paths q)
    (ha : Proof Δ (.eq (.app u xs) (rendered a))) (hb : Proof Δ (.eq (.app v xs) (rendered b)))
    (hc : Proof Δ (.eq (.app w xs) (rendered c))) (hd : Proof Δ (.eq (.app z xs) (rendered d)))
    (hg : Proof Δ (.eq (.app f xs) (triple x y (sourceJoin a b) (sourceJoin c d))))
    (hl : Proof Δ (.eq (.app p xs) l)) (hr : Proof Δ (.eq (.app t xs) r))
    (left : Proof Δ (rawAt q l (triple x y a c))) (right : Proof Δ (rawAt q r (triple x y b d))) :
    Proof Δ (rawAt q (.app (Source.Matrix.together u v w z f p t) xs)
      (triple x y (sourceJoin a b) (sourceJoin c d))) := by
  have grew := binaryComp .nodeCode _ _ xs ha (binaryComp .nodeCode _ _ xs hb hg)
  have lctx := binaryComp .nodeCode _ _ xs (fixedEq 8 hc) grew
  have rctx := binaryComp .nodeCode _ _ xs (fixedEq 8 hd) grew
  have pos := memTransport (Δ := Δ) (.refl (triple x y (sourceJoin a b) (sourceJoin c d)))
    (renderJoin a b).symmEq (presentTail _ (presentHead _ _))
  have no := memTransport (Δ := Δ) (.refl (triple x y (sourceJoin a b) (sourceJoin c d)))
    (mapTwo .nodeCode (.refl (.numeral 8)) (renderJoin c d).symmEq)
    (presentTail _ (presentTail _ (presentHead _ _)))
  refine unpackPair h ha hb hg pos (branch h hc hd grew (presentTail _ (presentTail _ no))
    (Keep.weaken h.keep hl lctx ?_ left) (Keep.weaken h.keep hr rctx ?_ right))
  · exact includeThree (presentTail _ (presentTail _ (presentTail _ (presentHead _ _))))
      (presentTail _ (presentHead _ _)) (presentHead _ _)
  · exact includeThree (presentTail _ (presentTail _ (presentTail _ (presentHead _ _))))
      (presentTail _ (presentTail _ (presentHead _ _))) (presentHead _ _)

def conjunction (h : Paths q)
    (left : Proof Δ (rawAt q l (triple x y a c))) (right : Proof Δ (rawAt q r (triple x y b d))) :
    Proof Δ (rawAt q (.binary Source.Matrix.conjunction
      (state x y (sourceJoin a b) (sourceJoin c d)) (.binary .pairCode l r))
      (triple x y (sourceJoin a b) (sourceJoin c d))) := by
  let i := sourceJoin a b
  let j := sourceJoin c d
  let k := Term.binary .pairCode l r
  let args := call x y i j k
  have first := (moreEq (firstFormula (Δ := Δ) x y i j k)).eqTrans (tailEq _ _)
  have second := (moreEq (secondFormula (Δ := Δ) x y i j k)).eqTrans (tailEq _ _)
  have child := childEq (Δ := Δ) x y i j k
  exact together h
    (unaryComp (Source.render templates) _ args
      ((unaryComp .leftCode _ args first).eqTrans (pairFields.left a b)))
    (unaryComp (Source.render templates) _ args
      ((unaryComp .rightCode _ args first).eqTrans (pairFields.right a b)))
    (unaryComp (Source.render templates) _ args
      ((unaryComp .leftCode _ args second).eqTrans (pairFields.left c d)))
    (unaryComp (Source.render templates) _ args
      ((unaryComp .rightCode _ args second).eqTrans (pairFields.right c d)))
    (contextEq x y i j k)
    ((unaryComp .leftCode _ args child).eqTrans (pairFields.left l r))
    ((unaryComp .rightCode _ args child).eqTrans (pairFields.right l r)) left right

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
