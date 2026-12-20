import TimeTravelZF.CertificatePremise

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Translation
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}


def split (i x y : Term n) := cons i (.binary .pairCode x y)
def lhsLt (i x y : Term n) : Proof Δ (lower (split i x y) (.unary .succ x)) :=
  TreeScan.extendBound (rightBound _ _) (TreeScan.replaceBound (nodeEq _ _) (.refl _) (leftBound x y))
def rhsLt (i x y : Term n) : Proof Δ (lower (split i x y) (.unary .succ y)) :=
  TreeScan.extendBound (rightBound _ _) (TreeScan.replaceBound (nodeEq _ _) (.refl _) (rightBound x y))

def leftAt (s : Program 2) (i x y w : Term n) :
    Proof Δ (gets s Target.l (split i x y) w x) :=
  (unaryComp .leftCode _ _ (MP.right (sourceAt _ _ _))).eqTrans (pairFields.left x y)
def rightAt (s : Program 2) (i x y w : Term n) :
    Proof Δ (gets s Target.r (split i x y) w y) :=
  (unaryComp .rightCode _ _ (MP.right (sourceAt _ _ _))).eqTrans (pairFields.right x y)
def fromLeft (s : Program 2) (i x y w : Term n) :
    Proof Δ (gets s (fetch Target.l W) (split i x y) w (.binary (scan s) x w)) :=
  prior (leftAt _ _ _ _ _) (depthAt _ _ _) (WidthScan.less w (lhsLt i x y))
def fromRight (s : Program 2) (i x y w : Term n) :
    Proof Δ (gets s (fetch Target.r W) (split i x y) w (.binary (scan s) y w)) :=
  prior (rightAt _ _ _ _ _) (depthAt _ _ _) (WidthScan.less w (rhsLt i x y))
def fromTail (s : Program 2) (i x w : Term n) :
    Proof Δ (gets s (fetch Target.raw W) (cons i x) w (.binary (scan s) x w)) :=
  prior (MP.right (sourceAt _ _ _)) (depthAt _ _ _) (WidthScan.less w (rightBound i x))

def fromDeeper (s : Program 2) (i x w : Term n) :
    Proof Δ (gets s (fetch Target.raw (succ.apply₁ W)) (cons i x) w
      (.binary (scan s) x (.unary .succ w))) :=
  prior (MP.right (sourceAt _ _ _)) (unaryComp .succ _ _ (depthAt _ _ _))
    (WidthScan.deeper w (rightBound i x))

end TimeTravelZF.Arithmetic.Certificate.Translation