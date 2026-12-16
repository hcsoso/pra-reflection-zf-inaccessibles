import TimeTravelZF.FundDepth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Funding
open Script.Scan Anchor Lowering Exit Reindex Placement
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def middle (x : Term n) := fst (snd x)
def midMap (e : Proof Δ (.eq a b)) : Proof Δ (.eq (middle a) (middle b)) := fstMap (restMap e)

def openDemand (t : Term n)
    (e : Proof Δ (.eq (middle (.app summaryStep (summaryArgs t))) x)) :
    Proof Δ (.eq (demand t) x) := (midMap (summaryOpen _)).eqTrans e

variable {ys : Fin 2 → Term n} {q₁ q₂ : Program 2}

def peelMid (h : Proof Δ (.eq (fst (.app q₂ ys)) x)) :
    Proof Δ (.eq (middle (.app (pairCode.apply₂ q₁ q₂) ys)) x) :=
  (fstMap (second q₁ (.refl (.app q₂ ys)))).eqTrans h

def childDemand (e : Proof Δ (.eq (.app q₁ ys) (summary x))) :
    Proof Δ (.eq (.app (leftCode.apply₁ (rightCode.apply₁ q₁)) ys) (demand x)) :=
  unaryComp .leftCode _ ys (unaryComp .rightCode _ ys e)

def leafDemand (u g l r : Term n) :
    Proof Δ (.eq (demand (Stock.cellTerm .zero u g l r)) .one) := by
  have h := summaryFields (Δ := Δ) .zero u g l r
  apply openDemand
  apply stop (f := middle) 0 midMap h.shape
  apply peelMid
  exact projectLeft (oneEq _)

def oneDemand (u g l : Term n) :
    Proof Δ (.eq (demand (Stock.cellTerm .one u g l .zero)) (demand l)) := by
  have h := summaryFields (Δ := Δ) .one u g l .zero
  apply openDemand
  apply pass (f := middle) 1 0 midMap h.shape
  apply stop (f := middle) 1 midMap h.shape
  apply peelMid
  exact fstMap (unaryComp .rightCode _ _ h.left)

def splitDemand (u g l r : Term n) :
    Proof Δ (.eq (demand (Stock.cellTerm (.numeral 2) u g l r))
      (larger (demand l) (demand r))) := by
  have h := summaryFields (Δ := Δ) (.numeral 2) u g l r
  apply openDemand
  apply pass (f := middle) 1 1 midMap h.shape
  apply pass (f := middle) 2 0 midMap h.shape
  apply peelMid
  apply stop (f := fst) 2 fstMap h.shape
  exact projectLeft (maximumEq (childDemand h.left) (childDemand h.right))

def required (f : Term n) := Term.unary .succ (.unary gradeCode f)

def cutDemand (f g l r : Term n) :
    Proof Δ (.eq (demand (cutCell f g l r))
      (larger (required f) (larger (demand l) (demand r)))) := by
  have h := summaryFields (Δ := Δ) (.numeral 3) (tagTerm 2 f) g l r
  apply openDemand
  apply pass (f := middle) 1 2 midMap h.shape
  apply pass (f := middle) 2 1 midMap h.shape
  apply peelMid
  apply pass (f := fst) 3 0 fstMap h.shape
  have body := (moreEq h.op).eqTrans (tailEq (.numeral 2) f)
  exact projectLeft (maximumEq (incEq (unaryComp gradeCode _ _ body))
    (maximumEq (childDemand h.left) (childDemand h.right)))

end TreeScan.Travel.Funding

end TimeTravelZF.Aux.Replay.Numeric.Internal
