import TimeTravelZF.CertificateInstall

/-! The syntax recursors use the same width addresses as the proof-tree
walk. Their course equations hold on open terms inside PRA. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

def env (s : Program 2) (x w : Term n) := atRow s (WidthScan.key x w)
def gets (s f : Program 2) (x w a : Term n) := Formula.eq (.app f (env s x w)) a

def addressEq (x w : Term n) :
    Proof Δ (.eq (.binary Indexed.address x w) (WidthScan.key x w)) := by
  let xs := slots x w
  have l : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have r : Proof Δ (.eq (.app (.proj 1) xs) w) := .equation (.proj 1 xs)
  exact binaryComp .pairCode _ _ xs l (binaryComp .add _ _ xs l (binaryComp .add _ _ xs l r))

def readAt (s : Program 2) (x w : Term n) :
    Proof Δ (.eq (.binary (scan s) x w) (.unary (course s) (WidthScan.key x w))) :=
  unaryComp (course s) Indexed.address (slots x w) (addressEq x w)

def unfoldAt (s : Program 2) (x w : Term n) :
    Proof Δ (.eq (.binary (scan s) x w) (.app s (env s x w))) :=
  (readAt s x w).eqTrans (Unary.courseEq _ _)

def sourceAt (s : Program 2) (x w : Term n) : Proof Δ (gets s X x w x) :=
  (unaryComp .leftCode _ (env s x w) (root s _)).eqTrans
    (pairFields.left x (WidthScan.reserve x w))

def depthAt (s : Program 2) (x w : Term n) : Proof Δ (gets s W x w w) := by
  let xs := env s x w
  have i := root (Δ := Δ) s (WidthScan.key x w)
  exact (binaryComp .sub _ _ xs (binaryComp .sub _ _ xs
    (unaryComp .rightCode _ xs i) (unaryComp .leftCode _ xs i))
    (unaryComp .leftCode _ xs i)).eqTrans (WidthScan.extract _ _)

def prior (p : Proof Δ (gets s f x w y)) (d : Proof Δ (gets s k x w v))
    (lt : Proof Δ (lower (WidthScan.key x w) (.unary .succ (WidthScan.key y v)))) :
    Proof Δ (gets s (fetch f k) x w (.binary (scan s) y v)) := by
  let i := WidthScan.key x w
  let xs := env s x w
  have key := binaryComp .pairCode _ _ xs p (binaryComp .add _ _ xs p
    (binaryComp .add _ _ xs p d))
  exact (ternaryComp .readTable _ _ _ xs (root s i) (tableAt s i) key).eqTrans
    ((TreeScan.readBelow s (lt.symmEq.eqTrans (addComm _ _))).eqTrans (readAt s y v).symmEq)

def leftBound (x y : Term n) : Proof Δ (lower (cons x y) (.unary .succ x)) :=
  withinOf ((addComm _ _).eqTrans (nodeGap x y).symmEq)
def rightBound (x y : Term n) : Proof Δ (lower (cons x y) (.unary .succ y)) :=
  withinOf ((addComm _ _).eqTrans (nodeRightGap x y).symmEq)

def nilEnv (w : Term n) : Proof Δ (envOk w .zero) := by
  let xs := env Context.step .zero w
  exact (unfoldAt Context.step .zero w).eqTrans
    (takeZero X (constNat 2 1) _ xs (sourceAt _ _ _) (constantAt 1 xs))

def extendEnv (form : Proof Δ (well w a)) (ctx : Proof Δ (envOk w b)) :
    Proof Δ (envOk w (cons a b)) := by
  let xs := env Context.step (cons a b) w
  have i := sourceAt (Δ := Δ) Context.step (cons a b) w
  have d := depthAt (Δ := Δ) Context.step (cons a b) w
  have old := (prior (MP.right i) d (WidthScan.less w (rightBound a b))).eqTrans ctx
  have head := (binaryComp Sentence.valid _ _ xs (MP.left i) d).eqTrans form
  exact (unfoldAt Context.step (cons a b) w).eqTrans
    (takeSucc X (constNat 2 1) _ xs (i.eqTrans (nodeEq _ _)) (matched head (constantAt 1 xs) old))

end TimeTravelZF.Arithmetic.Certificate.Assembly