import TimeTravelZF.CertificateAtoms

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

variable {t r : Program 2}

def classified (s : Program 2) (x w : Term n) := Term.unary .leftCode (.binary (scan s) x w)
def counted (s : Program 2) (x w : Term n) := Term.unary .rightCode (.binary (scan s) x w)

def tupleAt (f k : Program 2) (x w : Term n) :
    Proof Δ (.eq (.binary (scan (pairCode.apply₂ f k)) x w)
      (.binary .pairCode (.app f (env (pairCode.apply₂ f k) x w))
        (.app k (env (pairCode.apply₂ f k) x w)))) :=
  (unfoldAt _ _ _).eqTrans (binaryComp .pairCode f k _ (.refl _) (.refl _))

def firstAt (k : Program 2) (h : Proof Δ (gets (pairCode.apply₂ f k) f x w a)) :
    Proof Δ (.eq (.binary (leftCode.apply₁ (scan (pairCode.apply₂ f k))) x w) a) := by
  let xs := slots x w
  exact (unaryComp .leftCode _ xs (tupleAt f k x w)).eqTrans
    ((pairFields.left _ _).eqTrans h)

def lastAt (f : Program 2) (h : Proof Δ (gets (pairCode.apply₂ f k) k x w a)) :
    Proof Δ (.eq (counted (pairCode.apply₂ f k) x w) a) :=
  (mapOne .rightCode (tupleAt f k x w)).eqTrans ((pairFields.right _ _).eqTrans h)

def posDiff (lt : Proof Δ (lower w (.unary .succ x))) :
    Proof Δ (.eq (.binary .sub w x) (.unary .succ (.binary .sub w (.unary .succ x)))) := by
  let y := Term.binary .sub w (.unary .succ x)
  have split := lt.symmEq.eqTrans ((succAdd x y).eqTrans
    ((mapOne .succ (addComm x y)).eqTrans (succAdd y x).symmEq))
  exact (mapTwo .sub split (.refl x)).eqTrans (cancelAdd _ _)

def smallerAt (l : Proof Δ (gets s f a w x)) (r : Proof Δ (gets s k a w y))
    (lt : Proof Δ (lower y (.unary .succ x))) :
    Proof Δ (gets s (ifLt f k (constNat 2 1) (.zero 2)) a w .one) := by
  let xs := env s a w
  exact takeSucc _ (.zero 2) (constNat 2 1) xs
    ((binaryComp .sub k f xs r l).eqTrans (posDiff lt)) (constantAt 1 xs)

def variableOk (lt : Proof Δ (lower w (.unary .succ x))) :
    Proof Δ (expression w (cons .zero x)) := by
  let a := cons .zero x
  let xs := env Expression.step a w
  have i := sourceAt (Δ := Δ) Expression.step a w
  refine firstAt (f := Expression.classify) Symbol.listCheck ?_
  refine takeSucc X (.zero 2) _ xs (i.eqTrans (nodeEq _ _)) ?_
  exact branchHit _ 0 (smallerAt (MP.right i) (depthAt _ _ _) lt)

end TimeTravelZF.Arithmetic.Certificate.Assembly