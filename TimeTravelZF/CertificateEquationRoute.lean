import TimeTravelZF.CertificateWalkNumerals

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Unfold
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Base.Equations (given result applyP)
open Coding (node)
variable {n m k : Nat} {Δ : List (Formula n)} {x y z a b w f v : Term n}
variable {i j l : Nat} {p q u : Program 2}

def atInput (x : Term n) (j : Nat) := slots x (.numeral j)
def reads (x : Term n) (j : Nat) (p : Program 2) (y : Term n) :=
  Formula.eq (.app p (atInput x j)) y

def input (x : Term n) (j : Nat) : Proof Δ (reads x j Base.Equations.lhsTerm x) :=
  .equation (.proj 0 (atInput x j))
def index (x : Term n) (j : Nat) : Proof Δ (reads x j Base.Equations.index (.numeral j)) :=
  .equation (.proj 1 (atInput x j))

def arity (w f v : Term n) (j : Nat) :
    Proof Δ (reads (appCode w f v) j Base.Equations.arity w) :=
  MP.left (MP.right (input _ _))
def symbol (w f v : Term n) (j : Nat) :
    Proof Δ (reads (appCode w f v) j Base.Equations.fn f) :=
  MP.left (MP.right (MP.right (input _ _)))
def vector (w f v : Term n) (j : Nat) :
    Proof Δ (reads (appCode w f v) j Base.Equations.xs v) :=
  MP.right (MP.right (MP.right (input _ _)))

def applyRead {d : Nat} {ρ : Fin d → Term n} {s t r : Program d}
    (hw : Proof Δ (.eq (.app s ρ) w)) (hf : Proof Δ (.eq (.app t ρ) f))
    (hv : Proof Δ (.eq (.app r ρ) v)) :
    Proof Δ (.eq (.app (applyP s t r) ρ) (appCode w f v)) :=
  pairAt (constantAt 1 ρ) (pairAt hw (pairAt hf hv))

def hit (h : Proof Δ (reads x j (lhs Base.Equations.fn) (.numeral i)))
    (r : Proof Δ (reads x j p y)) : Proof Δ (reads x j (given i j p q) y) := by
  let ρ := atInput x j
  have test := matched (index (Δ := Δ) x j) (constantAt j ρ) (constantAt 1 ρ)
  exact takeSucc _ _ _ ρ (i := .zero) test (matched h (constantAt i ρ) r)

def skip (lt : l < j) (r : Proof Δ (reads x j q y)) :
    Proof Δ (reads x j (given i l p q) y) := by
  let ρ := atInput x j
  have test : Proof Δ (reads x j (Base.expect Base.Equations.index (constNat 2 l)) .zero) := by
    refine (gateEquation _ _ _ ρ (index x j) (constantAt l ρ)).eqTrans ?_
    have e := subtract (Δ := Δ) j l
    rw [show j-l = (j-l-1)+1 by omega] at e
    exact (mapThree .ifZero e (.refl _) (.refl _)).eqTrans (succBranch _ _ _)
  exact takeZero _ _ _ ρ test r

def choice := given 0 0 (constNat 2 Base.Equations.literal)
  (given 2 1 (lhs (Base.drop.apply₂ Base.Equations.sub Base.Equations.xs))
  (given 3 2 Base.Equations.compose (given 4 3 Base.Equations.atZero
    (given 4 4 Base.Equations.atNext (.zero 2)))))

def finish (h : Proof Δ (reads (appCode w f v) j choice y)) :
    Proof Δ (.eq (.binary result (appCode w f v) (.numeral j)) y) :=
  matched (MP.left (input _ _)) (constantAt 1 _) h

def tag (i l : Nat) (w v : Term n) (j : Nat) :
    Proof Δ (reads (appCode w (.numeral (node i l)) v) j
      (lhs Base.Equations.fn) (.numeral i)) :=
  MP.left ((symbol _ _ _ _).eqTrans (nodeNumeral i l))

def payload (i l : Nat) (w v : Term n) (j : Nat) :
    Proof Δ (reads (appCode w (.numeral (node i l)) v) j Base.Equations.sub (.numeral l)) :=
  MP.right ((symbol _ _ _ _).eqTrans (nodeNumeral i l))

def zero (m : Nat) (v : Term n) :
    Proof Δ (.eq (.binary result (appCode (.numeral m) (.numeral (program (.zero m))) v)
      .zero) zeroCode) :=
  finish (j := 0) (hit (tag 0 0 _ _ _) (constantAt _ _))

end TimeTravelZF.Arithmetic.Certificate.Template.Unfold
