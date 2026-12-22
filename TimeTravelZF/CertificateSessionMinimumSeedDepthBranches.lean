import TimeTravelZF.CertificateSessionMinimumSeedDepthFold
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

def leaf (p : Program 5) := call p W depth raw raw raw
def unary (p : Program 5) := call p W depth raw (child raw depth) raw
def binder (p : Program 5) := call p W depth raw (child raw (succ.apply₁ depth)) raw
def both (p : Program 5) := call p W depth raw (child left depth) (child right depth)

def leafEq (p : Program 5) (s : Program 2) (m d i x : Term n) :
    Proof Δ (reads s m d (cons i x) (leaf p) (.app p (five m d x x x))) :=
  callEq p (depthAt _ _ _) (level _ _ _ _) (tailAt _ _ _ _ _) (tailAt _ _ _ _ _) (tailAt _ _ _ _ _)

def unaryEq (p : Program 5) (s : Program 2) (m d i x : Term n) :
    Proof Δ (reads s m d (cons i x) (unary p) (.app p (five m d x (run s m d x) x))) :=
  callEq p (depthAt _ _ _) (level _ _ _ _) (tailAt _ _ _ _ _) (unaryAt _ _ _ _ _) (tailAt _ _ _ _ _)

def binderEq (p : Program 5) (s : Program 2) (m d i x : Term n) :
    Proof Δ (reads s m d (cons i x) (binder p) (.app p (five m d x (run s m (.unary .succ d) x) x))) :=
  callEq p (depthAt _ _ _) (level _ _ _ _) (tailAt _ _ _ _ _) (binderAt _ _ _ _ _) (tailAt _ _ _ _ _)

def bothEq (p : Program 5) (s : Program 2) (m d i x y : Term n) :
    Proof Δ (reads s m d (split i x y) (both p)
      (.app p (five m d (TreeScan.Travel.pair x y) (run s m d x) (run s m d y)))) :=
  callEq p (depthAt _ _ _) (level _ _ _ _) (tailAt _ _ _ _ _)
    (leftAt _ _ _ _ _ _) (rightAt _ _ _ _ _ _)

def choose (j : Nat) (a b : Program 2) :=
  ifZero.apply₃ (Symbol.flag (lhs node) (constNat 2 j)) b a

def hit (g : Program 2) (j : Nat) (h : Proof Δ (reads s m d (cons (.numeral j) x) f t)) :
    Proof Δ (reads s m d (cons (.numeral j) x) (choose j f g) t) := by
  let xs := env s (WidthScan.key (cons (.numeral j) x) d) m
  have tag := MP.left (here (Δ := Δ) s m d (cons (.numeral j) x))
  have u : Proof Δ (.eq (.app (Symbol.flag (lhs node) (constNat 2 j)) xs) .one) :=
    gateIntro tag (constantAt j xs) (.refl _) (constantAt 1 xs)
  exact takeSucc _ g f xs u h

def skip {i j : Nat} (lt : i < j) (g : Program 2)
    (h : Proof Δ (reads s m d (cons (.numeral j) x) f t)) :
    Proof Δ (reads s m d (cons (.numeral j) x) (choose i g f) t) := by
  let xs := env s (WidthScan.key (cons (.numeral j) x) d) m
  have tag := MP.left (here (Δ := Δ) s m d (cons (.numeral j) x))
  have v := subtract (Δ := Δ) j i
  have hd : j-i = (j-i-1)+1 := by omega
  rw [hd] at v
  have u : Proof Δ (.eq (.app (Symbol.flag (lhs node) (constNat 2 i)) xs) .zero) :=
    (gateEquation _ _ _ xs tag (constantAt i xs)).eqTrans
      ((mapThree .ifZero v (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
  exact takeZero _ f g xs u h

def close (h : Proof Δ (reads s m d x s t)) : Proof Δ (.eq (run s m d x) t) :=
  (unfoldAt s _ _).eqTrans h

end TimeTravelZF.Arithmetic.Certificate.SeedDescent.DepthFold
