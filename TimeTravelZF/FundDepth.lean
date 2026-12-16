import TimeTravelZF.SiteFresh

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Funding
open Script.Scan Anchor Lowering Exit Reindex Placement
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def depth (x : Term n) := fst (summary x)
def demand (x : Term n) := fst (snd (summary x))
def reserve (x : Term n) := plus (.numeral 5) (.binary .mul (.numeral 4) x)
def cost (x : Term n) := reserve (depth x)

variable {arity : Nat} {ys : Fin arity → Term n} {q₁ q₂ : Program arity}

def maximumEq (a : Proof Δ (.eq (.app q₁ ys) x)) (b : Proof Δ (.eq (.app q₂ ys) y)) :
    Proof Δ (.eq (.app (maximum q₁ q₂) ys) (larger x y)) :=
  ternaryComp .ifZero _ _ _ ys (binaryComp .sub _ _ ys b a) a b

def incEq (a : Proof Δ (.eq (.app q₁ ys) x)) :
    Proof Δ (.eq (.app (add.apply₂ q₁ (constNat arity 1)) ys) (.unary .succ x)) :=
  (binaryComp .add _ _ ys a (oneEq ys)).eqTrans
    ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _)))

def projectLeft (e : Proof Δ (.eq (.app q₁ ys) x)) :
    Proof Δ (.eq (fst (.app (pairCode.apply₂ q₁ q₂) ys)) x) :=
  (mapOne .leftCode (binaryComp .pairCode q₁ q₂ ys e (.refl _))).eqTrans (pairFields.left _ _)

def fstMap (e : Proof Δ (.eq a b)) : Proof Δ (.eq (fst a) (fst b)) := mapOne .leftCode e

def openDepth (t : Term n)
    (e : Proof Δ (.eq (fst (.app summaryStep (summaryArgs t))) x)) :
    Proof Δ (.eq (depth t) x) := (fstMap (summaryOpen _)).eqTrans e

def leafDepth (u g l r : Term n) :
    Proof Δ (.eq (depth (Stock.cellTerm .zero u g l r)) .zero) := by
  have h := summaryFields (Δ := Δ) .zero u g l r
  apply openDepth
  apply stop (f := fst) 0 fstMap h.shape
  exact projectLeft (numeralEquation _ 0)

def oneDepth (u g l : Term n) :
    Proof Δ (.eq (depth (Stock.cellTerm .one u g l .zero)) (.unary .succ (depth l))) := by
  have h := summaryFields (Δ := Δ) .one u g l .zero
  apply openDepth
  apply pass (f := fst) 1 0 fstMap h.shape
  apply stop (f := fst) 1 fstMap h.shape
  exact projectLeft (incEq (unaryComp .leftCode _ _ h.left))

def binaryDepth (j : Nat) (u g l r : Term n) :
    Proof Δ (.eq (depth (Stock.cellTerm (.numeral (2+j)) u g l r))
      (.unary .succ (larger (depth l) (depth r)))) := by
  have h := summaryFields (Δ := Δ) (.numeral (2+j)) u g l r
  apply openDepth
  have eq : 2+j = 1+(1+j) := Nat.add_assoc 1 1 j
  have tag : Proof Δ (.eq (.app shapeP (summaryArgs (Stock.cellTerm (.numeral (2+j)) u g l r)))
      (.numeral (1+(1+j)))) := by rw [← eq]; exact h.shape
  apply pass (f := fst) 1 (1+j) fstMap tag
  apply pass (f := fst) 2 j fstMap h.shape
  exact projectLeft (incEq (maximumEq (unaryComp .leftCode _ _ h.left)
    (unaryComp .leftCode _ _ h.right)))

end TreeScan.Travel.Funding

end TimeTravelZF.Aux.Replay.Numeric.Internal
