import TimeTravelZF.CertificateSessionSeedRebuild
import TimeTravelZF.CertificatePathCall
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDescent.DepthFold
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Translation (split lhsLt rhsLt)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
variable {n : Nat} {Δ : List (Formula n)}
variable {m d x y z i t : Term n} {s f g : Program 2}
set_option maxHeartbeats 650000

/-- The inner address indexes syntax and binder depth. The outer address
keeps the same parameter throughout the entire traversal. -/
def run (s : Program 2) (m d x : Term n) :=
  Term.binary (scan s) (WidthScan.key x d) m

def reads (s : Program 2) (m d x : Term n) (f : Program 2) (v : Term n) :=
  gets s f (WidthScan.key x d) m v

def node := leftCode.apply₁ X
def depth := sub.apply₂ (sub.apply₂ (rightCode.apply₁ X) node) node
def raw := rhs node
def left := leftCode.apply₁ raw
def right := rightCode.apply₁ raw
def child (f g : Program 2) := fetch (Indexed.address.apply₂ f g) W

def here (s : Program 2) (m d x : Term n) : Proof Δ (reads s m d x node x) :=
  (unaryComp .leftCode _ _ (sourceAt s (WidthScan.key x d) m)).eqTrans
    (pairFields.left x (WidthScan.reserve x d))

def level (s : Program 2) (m d x : Term n) : Proof Δ (reads s m d x depth d) := by
  have a := sourceAt (Δ := Δ) s (WidthScan.key x d) m
  have b := unaryComp .leftCode _ _ a
  exact (binaryComp .sub _ _ _ (binaryComp .sub _ _ _
    (unaryComp .rightCode _ _ a) b) b).eqTrans (WidthScan.extract x d)

def smaller (hy : Proof Δ (reads s m d x f y)) (hi : Proof Δ (reads s m d x g i))
    (lt : Proof Δ (lower (WidthScan.key x d) (.unary .succ (WidthScan.key y i)))) :
    Proof Δ (reads s m d x (child f g) (run s m i y)) :=
  Assembly.prior ((binaryComp Indexed.address _ _ _ hy hi).eqTrans (addressEq y i))
    (depthAt s _ m) (WidthScan.less m lt)

def tailAt (s : Program 2) (m d i x : Term n) :
    Proof Δ (reads s m d (cons i x) raw x) :=
  MP.right (here _ _ _ _)

def unaryAt (s : Program 2) (m d i x : Term n) :
    Proof Δ (reads s m d (cons i x) (child raw depth) (run s m d x)) :=
  smaller (tailAt _ _ _ _ _) (level _ _ _ _) (WidthScan.less d (rightBound i x))

def binderAt (s : Program 2) (m d i x : Term n) :
    Proof Δ (reads s m d (cons i x) (child raw (succ.apply₁ depth)) (run s m (.unary .succ d) x)) :=
  smaller (tailAt _ _ _ _ _) (unaryComp .succ _ _ (level _ _ _ _))
    (WidthScan.deeper d (rightBound i x))

def leftAt (s : Program 2) (m d i x y : Term n) :
    Proof Δ (reads s m d (split i x y) (child left depth) (run s m d x)) :=
  smaller ((unaryComp .leftCode _ _ (tailAt s m d i (TreeScan.Travel.pair x y))).eqTrans
    (pairFields.left x y)) (level _ _ _ _) (WidthScan.less d (lhsLt i x y))

def rightAt (s : Program 2) (m d i x y : Term n) :
    Proof Δ (reads s m d (split i x y) (child right depth) (run s m d y)) :=
  smaller ((unaryComp .rightCode _ _ (tailAt s m d i (TreeScan.Travel.pair x y))).eqTrans
    (pairFields.right x y)) (level _ _ _ _) (WidthScan.less d (rhsLt i x y))

end TimeTravelZF.Arithmetic.Certificate.SeedDescent.DepthFold
