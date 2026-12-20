import TimeTravelZF.CertificateWalk

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Walk
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {x y z d v a b t : Term n} {f g : Program 2}

variable {r : Mode n}

def left (r : Mode n) (x d : Term n) := Term.unary .leftCode (value r x d)
def right (r : Mode n) (x d : Term n) := Term.unary .rightCode (value r x d)

def vectorNil (r : Mode n) (d : Term n) :
    Proof Δ (here r .zero d Shift.vectorP .zero) := by
  let xs := frame r .zero d
  exact takeZero X (.zero 2) _ xs (source r _ d) (.equation (.zero xs))

def vectorCons (r : Mode n) (x y d : Term n) :
    Proof Δ (here r (cons x y) d Shift.vectorP (cons (left r x d) (right r y d))) := by
  let xs := frame r (cons x y) d
  have h := source (Δ := Δ) r (cons x y) d
  have a := same (MP.left h) (leftBound x y)
  have b := same (MP.right h) (rightBound x y)
  exact takeSucc X (.zero 2) _ xs (h.eqTrans (nodeEq _ _))
    (pairAt (unaryComp .leftCode _ xs a) (unaryComp .rightCode _ xs b))

def pass (r : Mode n) (a b x d : Term n) :
    Proof Δ (here r (appCode a b x) d Shift.appP (appCode a b (right r x d))) := by
  let xs := frame r (appCode a b x) d
  have u := MP.right (source (Δ := Δ) r (appCode a b x) d)
  have k := MP.right u
  have lt := rightBound (Δ := Δ) (.one : Term n) (cons a (cons b x))
  have ht := TreeScan.extendBound (withinPrev lt) (rightBound a (cons b x))
  have p := same (MP.right k) (TreeScan.extendBound (withinPrev ht) (rightBound b x))
  exact pairAt (constantAt 1 xs) (pairAt (MP.left u)
    (pairAt (MP.left k) (unaryComp .rightCode _ xs p)))

def binary (r : Mode n) (i : Nat) (x y d : Term n) :
    Proof Δ (here r (cons (.numeral i) (cons x y)) d Shift.binary
      (cons (.numeral i) (cons (value r x d) (value r y d)))) := by
  have h := source (Δ := Δ) r (cons (.numeral i) (cons x y)) d
  have lt := rightBound (Δ := Δ) (.numeral i) (cons x y)
  have l := same (MP.left (MP.right h)) (TreeScan.extendBound (withinPrev lt) (leftBound x y))
  have u := same (MP.right (MP.right h)) (TreeScan.extendBound (withinPrev lt) (rightBound x y))
  exact pairAt (MP.left h) (pairAt l u)

def quant (r : Mode n) (i : Nat) (x d : Term n) :
    Proof Δ (here r (cons (.numeral i) x) d Shift.quant
      (cons (.numeral i) (value r x (.unary .succ d)))) := by
  have h := source (Δ := Δ) r (cons (.numeral i) x) d
  exact pairAt (MP.left h) (deeper (MP.right h) (rightBound _ _))

def ordinary := Mode.plain (n := n) Shift.step
def parameter (t : Term n) := Mode.param Substitution.step t

def unpairLeft {m : Nat} {xs : Fin m → Term n} {p q : Program m}
    (h : Proof Δ (.eq a (.app (pairCode.apply₂ p q) xs))) :
    Proof Δ (.eq (.unary .leftCode a) (.app p xs)) := by
  have e := h.eqTrans (binaryComp .pairCode p q xs (.refl _) (.refl _))
  exact (mapOne .leftCode e).eqTrans (pairFields.left _ _)

def unpairRight {m : Nat} {xs : Fin m → Term n} {p q : Program m}
    (h : Proof Δ (.eq a (.app (pairCode.apply₂ p q) xs))) :
    Proof Δ (.eq (.unary .rightCode a) (.app q xs)) := by
  have e := h.eqTrans (binaryComp .pairCode p q xs (.refl _) (.refl _))
  exact (mapOne .rightCode e).eqTrans (pairFields.right _ _)

def shiftOpen (x d : Term n) :
    Proof Δ (.eq (left ordinary x d) (.app Shift.termPart (frame ordinary x d))) :=
  unpairLeft (p := Shift.termPart) (q := Shift.vectorP) (unfoldAt Shift.step x d)

def substOpen (x d t : Term n) :
    Proof Δ (.eq (left (parameter t) x d) (.app Substitution.part (triple Substitution.step x d t))) :=
  unpairLeft (p := Substitution.part) (q := Substitution.lift Shift.vectorP)
    (paramOpen Substitution.step x d t)

def vectorRead (h : Proof Δ (here ordinary x d Shift.vectorP a)) :
    Proof Δ (.eq (right ordinary x d) a) :=
  (unpairRight (p := Shift.termPart) (q := Shift.vectorP) (unfoldAt Shift.step x d)).eqTrans h

def vectorParam (h : Proof Δ (here (parameter t) x d Shift.vectorP a)) :
    Proof Δ (.eq (right (parameter t) x d) a) :=
  (unpairRight (p := Substitution.part) (q := Substitution.lift Shift.vectorP)
    (paramOpen Substitution.step x d t)).eqTrans (lift h)

end TimeTravelZF.Arithmetic.Certificate.Walk
