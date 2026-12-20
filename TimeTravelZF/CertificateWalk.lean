import TimeTravelZF.CertificateTemplateProof

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Walk
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {x y z d v a b t : Term n} {f g : Program 2}

/-- Both traversals use the same child addresses. The substitution traversal
also passes a fixed argument to each recursive call. -/
inductive Mode (n : Nat) where
  | plain (s : Program 2)
  | param (s : Program 3) (t : Term n)

def value (r : Mode n) (x d : Term n) : Term n :=
  match r with
  | .plain s => .binary (scan s) x d
  | .param s t => .ternary (Substitution.scanWith s) x d t

def history (r : Mode n) (i : Term n) : Term n :=
  match r with
  | .plain s => .unary (table s) i
  | .param s t => .binary (paramTable s) i t

def frame (r : Mode n) (x d : Term n) := slots (WidthScan.key x d) (history r (WidthScan.key x d))
def triple (s : Program 3) (x d t : Term n) :=
  Scan.inputs (WidthScan.key x d) (history (.param s t) (WidthScan.key x d)) t

def paramAddress (s : Program 3) (x d t : Term n) :
    Proof Δ (.eq (value (.param s t) x d) (.binary (paramCourse s) (WidthScan.key x d) t)) := by
  let xs := Scan.inputs x d t
  have h := (binaryComp Indexed.address (.proj 0) (.proj 1) xs
    (Proof.equation (Δ := Δ) (.proj 0 xs)) (.equation (.proj 1 xs))).eqTrans (addressEq x d)
  exact binaryComp (paramCourse s) _ (.proj 2) xs h (.equation (.proj 2 xs))

def paramOpen (s : Program 3) (x d t : Term n) :
    Proof Δ (.eq (value (.param s t) x d) (.app s (triple s x d t))) :=
  (paramAddress s x d t).eqTrans (courseEquation s _ t)

def here (r : Mode n) (x d : Term n) (f : Program 2) (z : Term n) :=
  Formula.eq (.app f (frame r x d)) z

def lift {s : Program 3} (h : Proof Δ (here (.param s t) x d f z)) :
    Proof Δ (.eq (.app (Substitution.lift f) (triple s x d t)) z) := by
  let xs := triple s x d t
  exact (binaryComp f (.proj 0) (.proj 1) xs (.equation (.proj 0 xs))
    (.equation (.proj 1 xs))).eqTrans h

def current (r : Mode n) (x d : Term n) :
    Proof Δ (here r x d (.proj 0) (WidthScan.key x d)) :=
  .equation (.proj 0 (frame r x d))

def source (r : Mode n) (x d : Term n) : Proof Δ (here r x d X x) :=
  (unaryComp .leftCode _ (frame r x d) (current r x d)).eqTrans
    (pairFields.left x (WidthScan.reserve x d))

def depth (r : Mode n) (x d : Term n) : Proof Δ (here r x d W d) := by
  let xs := frame r x d
  have i := current (Δ := Δ) r x d
  exact (binaryComp .sub _ _ xs (binaryComp .sub _ _ xs
    (unaryComp .rightCode _ xs i) (unaryComp .leftCode _ xs i))
    (unaryComp .leftCode _ xs i)).eqTrans (WidthScan.extract _ _)

variable {r : Mode n}
def below (r : Mode n)
    (lt : Proof Δ (lower (WidthScan.key x d) (.unary .succ (WidthScan.key y v)))) :
    Proof Δ (.eq (.ternary .readTable (WidthScan.key x d)
      (history r (WidthScan.key x d)) (WidthScan.key y v)) (value r y v)) := by
  match r with
  | .plain s =>
    exact (TreeScan.readBelow s (lt.symmEq.eqTrans (addComm _ _))).eqTrans (readAt s y v).symmEq
  | .param s t =>
    exact (TreeScan.paramRead s t lt).eqTrans (paramAddress s y v t).symmEq

def child (p : Proof Δ (here r x d f y)) (q : Proof Δ (here r x d g v))
    (lt : Proof Δ (lower (WidthScan.key x d) (.unary .succ (WidthScan.key y v)))) :
    Proof Δ (here r x d (fetch f g) (value r y v)) := by
  let xs := frame r x d
  have key := binaryComp .pairCode _ _ xs p (binaryComp .add _ _ xs p
    (binaryComp .add _ _ xs p q))
  exact (ternaryComp .readTable _ (.proj 1) _ xs (current r x d)
    (.equation (.proj 1 xs)) key).eqTrans (below r lt)

def same (p : Proof Δ (here r x d f y)) (lt : Proof Δ (lower x (.unary .succ y))) :
    Proof Δ (here r x d (fetch f W) (value r y d)) :=
  child p (depth _ _ _) (WidthScan.less d lt)

def deeper (p : Proof Δ (here r x d f y)) (lt : Proof Δ (lower x (.unary .succ y))) :
    Proof Δ (here r x d (fetch f (Program.succ.apply₁ W)) (value r y (.unary .succ d))) :=
  child p (unaryComp .succ _ _ (depth _ _ _)) (WidthScan.deeper d lt)

end TimeTravelZF.Arithmetic.Certificate.Walk
