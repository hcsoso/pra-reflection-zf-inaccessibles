import TimeTravelZF.DoubleConstructor

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Lowering Script.Scan

def hdP := tagP (.proj 0 : Program 2)
def metadata := rightCode.apply₁ hdP
def shapeP := leftCode.apply₁ hdP
def instructionP := leftCode.apply₁ metadata
def gammaP := rightCode.apply₁ metadata
def readChild (side : Program 1) : Program 2 :=
  readTable.apply₃ (.proj 0) (.proj 1) (side.apply₁ (bodyP (.proj 0)))
def lowering := rebuildP shapeP instructionP gammaP (readChild .leftCode) (readChild .rightCode)
def lowered (x : Term n) := Term.unary lowerCode x
def lowerArgs (x : Term n) : Fin 2 → Term n :=
  Fin.cases x (Fin.cases (.unary (table lowering) x) Fin.elim0)

def lowerOpen (x : Term n) :
    Proof Δ (.eq (lowered x) (.app lowering (lowerArgs x))) :=
  Unary.courseEq lowering x

structure LowerFields (Δ : List (Formula n)) (xs : Fin 2 → Term n) (s u g l r : Term n) where
  shape : Proof Δ (.eq (.app shapeP xs) s)
  op : Proof Δ (.eq (.app instructionP xs) u)
  ctx : Proof Δ (.eq (.app gammaP xs) g)
  left : Proof Δ (.eq (.app (readChild .leftCode) xs) (lowered l))
  right : Proof Δ (.eq (.app (readChild .rightCode) xs) (lowered r))

def lowerFields (s u g l r : Term n) :
    LowerFields Δ (lowerArgs (Stock.cellTerm s u g l r)) s u g l r := by
  let x := Stock.cellTerm s u g l r
  let xs := lowerArgs x
  let h := Term.binary .pairCode s (.binary .pairCode u g)
  have i : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have header := (firstEq i).eqTrans (headEq h (.binary .pairCode l r))
  have key := (unaryComp .rightCode _ xs header).eqTrans (pairFields.right _ _)
  have children := (moreEq i).eqTrans (tailEq h (.binary .pairCode l r))
  have a := (unaryComp .leftCode _ xs children).eqTrans (pairFields.left l r)
  have b := (unaryComp .rightCode _ xs children).eqTrans (pairFields.right l r)
  exact ⟨(unaryComp .leftCode _ xs header).eqTrans (pairFields.left _ _),
    (unaryComp .leftCode _ xs key).eqTrans (pairFields.left _ _),
    (unaryComp .rightCode _ xs key).eqTrans (pairFields.right _ _),
    (ternaryComp .readTable _ (.proj 1) _ xs i (.equation (.proj 1 xs)) a).eqTrans
      (leftRead lowering h l r),
    (ternaryComp .readTable _ (.proj 1) _ xs i (.equation (.proj 1 xs)) b).eqTrans
      (rightRead lowering h l r)⟩

variable {k : Nat} {xs : Fin k → Term n} {p : Program k} {x : Term n}

def skipLt (i j : Nat) (a : Program k) {b : Program k}
    (tag : Proof Δ (.eq (.app p xs) (.numeral (i+j))))
    (h : Proof Δ (.eq (.app b xs) x)) :
    Proof Δ (.eq (.app (ifLt p (constNat k i) a b) xs) x) := by
  have z := (binaryComp .sub _ _ xs (numeralEquation xs i) tag).eqTrans
    ((mapTwo .sub (.refl _) (numeralSum i j).symmEq).eqTrans (subBound _ _))
  exact takeZero _ _ _ xs z h

def takeLt (i : Nat) {a : Program k} (b : Program k)
    (tag : Proof Δ (.eq (.app p xs) (.numeral i)))
    (h : Proof Δ (.eq (.app a xs) x)) :
    Proof Δ (.eq (.app (ifLt p (constNat k (i+1)) a b) xs) x) := by
  have pos := (binaryComp .sub _ _ xs (numeralEquation xs (i+1)) tag).eqTrans
    ((mapTwo .sub (numeralSum i 1).symmEq (.refl _)).eqTrans (cancelFirst _ _))
  exact takeSucc _ _ _ xs (i := .zero) pos h

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
