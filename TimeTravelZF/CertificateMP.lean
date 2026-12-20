import TimeTravelZF.CertificateIntroSound

/-! Modus ponens checks the complete major sequent against the minor
sequent and the recorded cut formula. Both children must occur strictly
before the parent in the numerical table. -/

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Scan.MP
open PRLogic PRA Program Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {w g a b p q x y : Term n}

def code (a p q : Term n) := cons (.numeral 3) (cons a (cons p q))
def lhs (f : Program m) := tailP.apply₁ f
def rhs (f : Program m) := headP.apply₁ f

def left {xs : Fin m → Term n} {f : Program m}
    (h : Proof Δ (.eq (.app f xs) (cons x y))) :
    Proof Δ (.eq (.app (lhs f) xs) x) :=
  (unaryComp tailP _ xs h).eqTrans (pairFields.tailNode _ _)

def right {xs : Fin m → Term n} {f : Program m}
    (h : Proof Δ (.eq (.app f xs) (cons x y))) :
    Proof Δ (.eq (.app (rhs f) xs) y) :=
  (unaryComp headP _ xs h).eqTrans (pairFields.headNode _ _)

def matched {xs : Fin m → Term n} {f g k : Program m}
    (l : Proof Δ (.eq (.app f xs) x)) (r : Proof Δ (.eq (.app g xs) x))
    (h : Proof Δ (.eq (.app k xs) y)) : Proof Δ (.eq (.app (gate f g k) xs) y) := by
  have z := diffSelf (Δ := Δ) x
  exact (gateEquation _ _ _ xs l r).eqTrans
    ((mapThree .ifZero z (.refl _) (.refl _)).eqTrans ((zeroBranch _ _).eqTrans
      ((mapThree .ifZero z h (.refl _)).eqTrans (zeroBranch _ _))))

def major : Program 3 := .proj 1
def minor : Program 3 := .proj 2
def resultBody := rhs (rhs (rhs (rhs major)))
def frame (body : Program 3) := nodeCode.apply₂ (lhs minor)
  (nodeCode.apply₂ (lhs (rhs minor)) body)
def expected := frame (nodeCode.apply₂ (constNat 3 3) (nodeCode.apply₂ (.proj 0) resultBody))
def combine := ifZero.apply₃ minor (.zero 3)
  (gate (.proj 0) (rhs (rhs minor)) (gate major expected (frame resultBody)))

def combineEq (w g a b : Term n) :
    Proof Δ (.eq (.ternary combine a (seq w g (arrow a b)) (seq w g a)) (seq w g b)) := by
  let xs := inputs a (seq w g (arrow a b)) (seq w g a)
  have key : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 xs)
  have l : Proof Δ (.eq (.app major xs) (seq w g (arrow a b))) := .equation (.proj 1 xs)
  have r : Proof Δ (.eq (.app minor xs) (seq w g a)) := .equation (.proj 2 xs)
  have body : Proof Δ (.eq (.app resultBody xs) b) := right (right (right (right l)))
  have build {f : Program 3} {t : Term n} (h : Proof Δ (.eq (.app f xs) t)) :
      Proof Δ (.eq (.app (frame f) xs) (seq w g t)) :=
    binaryComp .nodeCode _ _ xs (left r) (binaryComp .nodeCode _ _ xs (left (right r)) h)
  have check : Proof Δ (.eq (.app expected xs) (seq w g (arrow a b))) :=
    build (binaryComp .nodeCode _ _ xs (constantAt 3 xs) (binaryComp .nodeCode _ _ xs key body))
  exact takeSucc minor (.zero 3) _ xs (r.eqTrans (nodeEq _ _))
    (matched key (right (right r)) (matched l check (build body)))

def children := rhs (rhs (.proj 0 : Program 2))
def lookup (arg : Program 2) := readTable.apply₃ (.proj 0) (.proj 1) arg
def evaluate := combine.apply₃ (lhs (rhs (.proj 0)))
  (lookup (lhs children)) (lookup (rhs children))
def dispatch (other : Program 2) := ifZero.apply₃ (tagTest 3) other evaluate
def core (other : Program 2) := withIntro (dispatch other)

def descend {x y z d e : Term n}
    (u : Proof Δ (.eq x (.binary .add d (.unary .succ y))))
    (v : Proof Δ (.eq y (.binary .add e (.unary .succ z)))) :
    Proof Δ (.eq x (.binary .add (.binary .add d (.unary .succ e)) (.unary .succ z))) :=
  TreeScan.descend u ((mapOne .succ v).eqTrans (succAdd _ _).symmEq)

variable (other : Program 2)
def execute (l : Proof Δ (.eq (read (core other) p) (seq w g (arrow a b))))
    (r : Proof Δ (.eq (read (core other) q) (seq w g a))) :
    Proof Δ (.eq (read (core other) (code a p q)) (seq w g b)) := by
  let f := step (core other)
  let z := code a p q
  let t := Term.unary (table f) z
  let xs := slots z t
  have i : Proof Δ (.eq (.app (.proj 0) xs) z) := .equation (.proj 0 xs)
  have j : Proof Δ (.eq (.app (.proj 1) xs) t) := .equation (.proj 1 xs)
  have enter := descend (nodeRightGap (Δ := Δ) (.numeral 3) (cons a (cons p q)))
    (nodeRightGap a (cons p q))
  have kids : Proof Δ (.eq (.app children xs) (cons p q)) := right (right i)
  have h₁ : Proof Δ (.eq (.app (lookup (lhs children)) xs) (seq w g (arrow a b))) :=
    (ternaryComp .readTable _ _ _ xs i j (left kids)).eqTrans
      ((TreeScan.readBelow f (descend enter (nodeGap p q))).eqTrans l)
  have h₂ : Proof Δ (.eq (.app (lookup (rhs children)) xs) (seq w g a)) :=
    (ternaryComp .readTable _ _ _ xs i j (right kids)).eqTrans
      ((TreeScan.readBelow f (descend enter (nodeRightGap p q))).eqTrans r)
  have h : Proof Δ (.eq (.app evaluate xs) (seq w g b)) :=
    (ternaryComp combine _ _ _ xs (left (right i)) h₁ h₂).eqTrans (combineEq _ _ _ _)
  let data := cons a (cons p q)
  refine (Unary.courseEq f z).eqTrans (takeZero tag (core other) _ xs (tagEq 3 4 data t) ?_)
  refine takeZero (tagTest 2) (dispatch other) _ xs (tagEq 3 2 data t) ?_
  exact takeSucc (tagTest 3) other evaluate xs (tagEq 3 3 data t) h

end TimeTravelZF.Arithmetic.Certificate.Scan.MP