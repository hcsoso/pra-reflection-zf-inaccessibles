import TimeTravelZF.CertificateRead

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

def branchHit (g : Program 2) (j : Nat) (h : Proof Δ (gets s f (cons (.numeral j) x) w a)) :
    Proof Δ (gets s (Symbol.branch j f g) (cons (.numeral j) x) w a) := by
  let xs := env s (cons (.numeral j) x) w
  have tag := MP.left (sourceAt (Δ := Δ) s (cons (.numeral j) x) w)
  have u : Proof Δ (.eq (.app (Symbol.flag (lhs X) (constNat 2 j)) xs) .one) :=
    gateIntro tag (constantAt j xs) (.refl _) (constantAt 1 xs)
  exact takeSucc _ g f xs u h

def branchSkip {i j : Nat} (lt : i < j) (g : Program 2)
    (h : Proof Δ (gets s f (cons (.numeral j) x) w a)) :
    Proof Δ (gets s (Symbol.branch i g f) (cons (.numeral j) x) w a) := by
  let xs := env s (cons (.numeral j) x) w
  have tag := MP.left (sourceAt (Δ := Δ) s (cons (.numeral j) x) w)
  have v := subtract (Δ := Δ) j i
  have hd : j-i = (j-i-1)+1 := by omega
  rw [hd] at v
  have u : Proof Δ (.eq (.app (Symbol.flag (lhs X) (constNat 2 i)) xs) .zero) :=
    (gateEquation _ _ _ xs tag (constantAt i xs)).eqTrans
      ((mapThree .ifZero v (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
  exact takeZero _ f g xs u h

def sent {i : Nat} (t : Program 2)
    (e : Sentence.step = Symbol.ensure X t)
    (h : Proof Δ (gets Sentence.step t (cons (.numeral i) x) w .one)) :
    Proof Δ (well w (cons (.numeral i) x)) := by
  let a := cons (.numeral i) x
  have value := takeSucc X (.zero 2) t (env Sentence.step a w)
    ((sourceAt _ _ _).eqTrans (nodeEq _ _)) h
  change Proof Δ (.eq (.app (Symbol.ensure X t) _) _) at value
  rw [← e] at value
  exact (unfoldAt Sentence.step a w).eqTrans value

def select := Symbol.branch 0 (Symbol.flag Symbol.tail (.zero 2))
  (Symbol.branch 1 Sentence.equality (Symbol.branch 2 Sentence.connective
    (Symbol.branch 3 Sentence.connective (Symbol.branch 4 Sentence.quantifier
      (Symbol.branch 5 Sentence.quantifier (.zero 2))))))

def bottom : Term n := cons .zero .zero
def neg (a : Term n) := arrow a bottom
def conj (a b : Term n) := cons (.numeral 2) (cons a b)

def bottomOk (w : Term n) : Proof Δ (well w bottom) := by
  let xs := env Sentence.step (bottom : Term n) w
  have p := sourceAt (Δ := Δ) Sentence.step (bottom : Term n) w
  refine sent (i := 0) select rfl (branchHit _ 0 ?_)
  exact gateIntro (MP.right p) (.equation (.zero xs)) (.refl _) (constantAt 1 xs)

def connective (j : Nat) (u : Proof Δ (well w a)) (v : Proof Δ (well w b)) :
    Proof Δ (gets Sentence.step Sentence.connective (cons (.numeral j) (cons a b)) w .one) := by
  let x := cons (.numeral j) (cons a b)
  let xs := env Sentence.step x w
  have i := sourceAt (Δ := Δ) Sentence.step x w
  have d := depthAt (Δ := Δ) Sentence.step x w
  have children := MP.right i
  have lt := rightBound (Δ := Δ) (.numeral j) (cons a b)
  have l := (prior (MP.left children) d (WidthScan.less w
    (TreeScan.extendBound (withinPrev lt) (leftBound _ _)))).eqTrans u
  have r := (prior (MP.right children) d (WidthScan.less w
    (TreeScan.extendBound (withinPrev lt) (rightBound _ _)))).eqTrans v
  exact takeSucc Symbol.tail (.zero 2) _ xs (children.eqTrans (nodeEq _ _))
    (matched l (constantAt 1 xs) (matched r (constantAt 1 xs) (constantAt 1 xs)))

def andOk (u : Proof Δ (well w a)) (v : Proof Δ (well w b)) :
    Proof Δ (well w (conj a b)) :=
  sent (i := 2) select rfl (branchSkip (i := 0) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchHit _ 2 (connective 2 u v))))

def arrowOk (u : Proof Δ (well w a)) (v : Proof Δ (well w b)) :
    Proof Δ (well w (arrow a b)) :=
  sent (i := 3) select rfl (branchSkip (i := 0) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _
      (branchHit _ 3 (connective 3 u v)))))

def negOk (u : Proof Δ (well w a)) : Proof Δ (well w (neg a)) := arrowOk u (bottomOk w)

end TimeTravelZF.Arithmetic.Certificate.Assembly