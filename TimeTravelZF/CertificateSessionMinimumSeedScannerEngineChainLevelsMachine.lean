import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainLevels
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.TwoLevels
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Translation (split lhsLt rhsLt)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
variable {n : Nat} {Δ : List (Formula n)}
variable {o m d x y z i t : Term n} {s f g : Program 2}
set_option maxHeartbeats 650000

open SeedDescent.DepthFold (Check six depth level smaller)
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.term Test.termEq)
set_option maxRecDepth 8000
set_option pp.maxSteps 100

/-- Each binder increments its own depth. The inner key carries object
depth, the outer one carries arithmetic depth. -/
def run (s : Program 2) (m d o x : Term n) :=
  SeedDescent.DepthFold.run s m d (WidthScan.key x o)
def reads (s : Program 2) (m d o x : Term n) (f : Program 2) (v : Term n) :=
  SeedDescent.DepthFold.reads s m d (WidthScan.key x o) f v
def node := leftCode.apply₁ SeedDescent.DepthFold.node
def idx := Program.sub.apply₂ (Program.sub.apply₂ (rightCode.apply₁ SeedDescent.DepthFold.node) node) node
def raw := MP.rhs node
def left := leftCode.apply₁ raw
def right := rightCode.apply₁ raw
def child (f h g : Program 2) := SeedDescent.DepthFold.child (Indexed.address.apply₂ f h) g

def here (s : Program 2) (m d o x : Term n) : Proof Δ (reads s m d o x node x) :=
  (unaryComp .leftCode _ _ (SeedDescent.DepthFold.here s m d (WidthScan.key x o))).eqTrans
    (pairFields.left x (WidthScan.reserve x o))
def objAt (s : Program 2) (m d o x : Term n) : Proof Δ (reads s m d o x idx o) := by
  have a := SeedDescent.DepthFold.here (Δ := Δ) s m d (WidthScan.key x o)
  have b := unaryComp .leftCode _ _ a
  exact (binaryComp .sub _ _ _ (binaryComp .sub _ _ _
    (unaryComp .rightCode _ _ a) b) b).eqTrans (WidthScan.extract x o)
def smallerAt {h : Program 2} {j : Term n}
    (hy : Proof Δ (reads s m d o x f y)) (hj : Proof Δ (reads s m d o x h j))
    (hi : Proof Δ (reads s m d o x g i))
    (lt : Proof Δ (lower (Spec.key x o d) (.unary .succ (Spec.key y j i)))) :
    Proof Δ (reads s m d o x (child f h g) (run s m i j y)) :=
  SeedDescent.DepthFold.smaller ((binaryComp Indexed.address _ _ _ hy hj).eqTrans (addressEq y j)) hi lt

def tailAt (s : Program 2) (m d o i x : Term n) :
    Proof Δ (reads s m d o (cons i x) raw x) :=
  MP.right (here _ _ _ _ _)
def unaryAt (s : Program 2) (m d o i x : Term n) :
    Proof Δ (reads s m d o (cons i x) (child raw idx depth) (run s m d o x)) :=
  smallerAt (tailAt _ _ _ _ _ _) (objAt _ _ _ _ _) (level _ _ _ _)
    (WidthScan.less d (WidthScan.less o (rightBound i x)))
def objChild (s : Program 2) (m d o i x : Term n) :
    Proof Δ (reads s m d o (cons i x) (child raw (succ.apply₁ idx) depth) (run s m d (.unary .succ o) x)) :=
  smallerAt (tailAt _ _ _ _ _ _) (unaryComp .succ _ _ (objAt _ _ _ _ _)) (level _ _ _ _)
    (WidthScan.less d (WidthScan.deeper o (rightBound i x)))
def numChild (s : Program 2) (m d o i x : Term n) :
    Proof Δ (reads s m d o (cons i x) (child raw idx (succ.apply₁ depth)) (run s m (.unary .succ d) o x)) :=
  smallerAt (tailAt _ _ _ _ _ _) (objAt _ _ _ _ _) (unaryComp .succ _ _ (level _ _ _ _))
    (WidthScan.deeper d (WidthScan.less o (rightBound i x)))

def leftVal (s : Program 2) (m d o i x y : Term n) :
    Proof Δ (reads s m d o (split i x y) left x) :=
  (unaryComp .leftCode _ _ (tailAt s m d o i (pair x y))).eqTrans (pairFields.left x y)
def leftAt (s : Program 2) (m d o i x y : Term n) :
    Proof Δ (reads s m d o (split i x y) (child left idx depth) (run s m d o x)) :=
  smallerAt (leftVal _ _ _ _ _ _ _) (objAt _ _ _ _ _) (level _ _ _ _)
    (WidthScan.less d (WidthScan.less o (lhsLt i x y)))

def rightVal (s : Program 2) (m d o i x y : Term n) :
    Proof Δ (reads s m d o (split i x y) right y) :=
  (unaryComp .rightCode _ _ (tailAt s m d o i (pair x y))).eqTrans (pairFields.right x y)
def rightAt (s : Program 2) (m d o i x y : Term n) :
    Proof Δ (reads s m d o (split i x y) (child right idx depth) (run s m d o y)) :=
  smallerAt (rightVal _ _ _ _ _ _ _) (objAt _ _ _ _ _) (level _ _ _ _)
    (WidthScan.less d (WidthScan.less o (rhsLt i x y)))

def seven (m d o x y p q : Term n) : Fin 7 → Term n := Fin.cases m (six d o x y p q)
def arguments (a b u v : Program 2) : Arguments 2 7 :=
  .cons W (.cons depth (.cons idx (.cons a (.cons b (.cons u (.cons v .nil))))))
def emit (code : Term 7) (a b u v : Program 2) := Program.comp (Test.term code) (arguments a b u v)
def emitAt (code : Term 7) {a b u v : Program 2} {p q : Term n}
    (ha : Proof Δ (reads s m d o z a x)) (hb : Proof Δ (reads s m d o z b y))
    (hu : Proof Δ (reads s m d o z u p)) (hv : Proof Δ (reads s m d o z v q)) :
    Proof Δ (reads s m d o z (emit code a b u v) (code.subst (seven m d o x y p q))) := by
  let ρ := env s (Spec.key z o d) m
  let ps := arguments a b u v
  refine Proof.eqTrans (Proof.replaceArgs (f := Test.term code) (xs := argumentTerms ρ ps)
    (ys := seven m d o x y p q) (.equation (.comp _ ps ρ)) ?_) (Test.termEq _ _)
  exact Fin.cases (depthAt _ _ _) (Fin.cases (level _ _ _ _) (Fin.cases (objAt _ _ _ _ _)
    (Fin.cases ha (Fin.cases hb (Fin.cases hu (Fin.cases hv (fun j => Fin.elim0 j)))))))
def choose (j : Nat) (a b : Program 2) :=
  ifZero.apply₃ (Symbol.flag (MP.lhs node) (constNat 2 j)) b a

def hit (g : Program 2) (j : Nat) (h : Proof Δ (reads s m d o (cons (.numeral j) x) f t)) :
    Proof Δ (reads s m d o (cons (.numeral j) x) (choose j f g) t) := by
  let xs := env s (Spec.key (cons (.numeral j) x) o d) m
  have tag := MP.left (here (Δ := Δ) s m d o (cons (.numeral j) x))
  have u : Proof Δ (.eq (.app (Symbol.flag (lhs node) (constNat 2 j)) xs) .one) :=
    gateIntro tag (constantAt j xs) (.refl _) (constantAt 1 xs)
  exact takeSucc _ g f xs u h

def skip {i j : Nat} (lt : i < j) (g : Program 2)
    (h : Proof Δ (reads s m d o (cons (.numeral j) x) f t)) :
    Proof Δ (reads s m d o (cons (.numeral j) x) (choose i g f) t) := by
  let xs := env s (Spec.key (cons (.numeral j) x) o d) m
  have tag := MP.left (here (Δ := Δ) s m d o (cons (.numeral j) x))
  have v := subtract (Δ := Δ) j i
  have hd : j-i = (j-i-1)+1 := by omega
  rw [hd] at v
  have u : Proof Δ (.eq (.app (Symbol.flag (lhs node) (constNat 2 i)) xs) .zero) :=
    (gateEquation _ _ _ xs tag (constantAt i xs)).eqTrans
      ((mapThree .ifZero v (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
  exact takeZero _ f g xs u h


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.TwoLevels
