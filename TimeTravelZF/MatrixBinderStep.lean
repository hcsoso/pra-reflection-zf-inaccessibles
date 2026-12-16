import TimeTravelZF.MatrixOpenRules

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

variable {xs : Fin 2 → Term n} {u s v f z p : Program 2}

def bindWith (h : BinderPaths q)
    (ha : Proof Δ (.eq (.app u xs) (rendered a)))
    (hs : Proof Δ (.eq (.app s xs) (rendered (shifted b))))
    (hb : Proof Δ (.eq (.app v xs) (rendered b)))
    (hg : Proof Δ (.eq (.app f xs) (triple x y (existsCode a) (existsCode b))))
    (hz : Proof Δ (.eq (.app z xs) (raised x y (existsCode a) (existsCode b))))
    (hl : Proof Δ (.eq (.app p xs) l))
    (sa : Proof Δ (fitsAt d (existsCode a))) (sb : Proof Δ (fitsAt d (existsCode b)))
    (prev : Proof Δ (rawAt q l (triple (.unary .succ x) (.unary .succ y) a b))) :
    Proof Δ (rawAt q (.app (Source.Matrix.bindWith u s v f z p) xs)
      (triple x y (existsCode a) (existsCode b))) := by
  have grew := binaryComp .nodeCode _ _ xs ha hz
  have sub := binaryComp .nodeCode _ _ xs (fixedEq 8 hb) grew
  have pos := memTransport (Δ := Δ) (.refl (triple x y (existsCode a) (existsCode b)))
    (renderExists a).symmEq (presentTail _ (presentHead _ _))
  have e := (mapOne (Source.render templates) (shiftExists (Δ := Δ) b)).eqTrans (renderExists _)
  have neg := memTransport (.refl (raised x y (existsCode a) (existsCode b)))
    (mapTwo .nodeCode (.refl (.numeral 8)) e.symmEq)
    (presentTail _ (presentTail _ (presentHead _ _)))
  refine witness h ha hg pos (liftTriple x y sa sb)
    (openRule h hs (numeralEquation xs 0) grew (presentTail _ neg) ?_)
  have eq := mapTwo .nodeCode (mapTwo .nodeCode (.refl (.numeral 8)) (reopen (existsScope sb)))
    (Proof.refl (push (rendered a) (raised x y (existsCode a) (existsCode b))))
  exact transport (.refl _) eq (Keep.weaken h.keep hl sub
    (includeThree (presentTail _ (presentTail _ (presentHead _ _)))
      (presentTail _ (presentHead _ _)) (presentHead _ _)) prev)

def binder (h : BinderPaths q)
    (sa : Proof Δ (fitsAt d (existsCode a))) (sb : Proof Δ (fitsAt d (existsCode b)))
    (prev : Proof Δ (rawAt q l (triple (.unary .succ x) (.unary .succ y) a b))) :
    Proof Δ (rawAt q (.binary Source.Matrix.binder (state x y (existsCode a) (existsCode b)) l)
      (triple x y (existsCode a) (existsCode b))) := by
  let i := existsCode a
  let j := existsCode b
  let args := call x y i j l
  have left := firstFormula (Δ := Δ) x y i j l
  have right := secondFormula (Δ := Δ) x y i j l
  have raisedBody := (unaryComp formulaLift _ args right).eqTrans (shiftExists b)
  exact bindWith h
    (unaryComp (Source.render templates) _ args ((moreEq left).eqTrans (tailEq _ _)))
    (unaryComp (Source.render templates) _ args ((moreEq raisedBody).eqTrans (tailEq _ _)))
    (unaryComp (Source.render templates) _ args ((moreEq right).eqTrans (tailEq _ _)))
    (contextEq x y i j l) (raisedEq x y i j l) (childEq x y i j l) sa sb prev

def binderStep {m i j : Term n} (h : BinderPaths q)
    (room : Room Δ x y m r i j (existsCode a) (existsCode b))
    (sa : Proof Δ (fitsAt d (existsCode a))) (sb : Proof Δ (fitsAt d (existsCode b)))
    (child : Room Δ x y m (.unary .pred r) (.unary .succ i) (.unary .succ j) a b →
      Proof Δ (valid q x y m (.unary .pred r) (.unary .succ i) (.unary .succ j) a b)) :
    Proof Δ (valid q x y m r i j (existsCode a) (existsCode b)) :=
  Close.rawMove (atExists room.toPosition a b room.fit) (.refl _) (binder h sa sb (child room.binder))

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
