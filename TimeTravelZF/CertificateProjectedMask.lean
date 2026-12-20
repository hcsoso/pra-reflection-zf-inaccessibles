import TimeTravelZF.CertificateProjectedCases

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.TupleSyntax
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Descent (Spec room)
open Script.Scan (passLive needZero)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}


def positive (p : Program 1) := ifZero.apply₃ p (.zero 1) (constNat 1 1)
def terms : Spec := ⟨positive termArity, Projected.termP, Expression.valid⟩
def atoms : Spec := ⟨positive atomArity, Projected.atomP, Sentence.valid⟩
def forms : Spec := ⟨positive formulaArity, Projected.formP, Sentence.valid⟩

def posEq (p : Program 1) (x : Term n) :
    Proof Δ (.eq (.unary (positive p) x) (.ternary .ifZero (.unary p x) .zero .one)) := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  exact ternaryComp .ifZero p (.zero 1) (constNat 1 1) xs (.refl _) (.equation (.zero xs))
    (constantAt 1 xs)

variable {p q : Program 1}
def zeroMask (h : Proof Δ (.eq (.unary p x) .zero)) :
    Proof Δ (.eq (.unary (positive p) x) .zero) :=
  (posEq p x).eqTrans ((mapThree .ifZero h (.refl _) (.refl _)).eqTrans (zeroBranch _ _))

def unmask (h : Proof Δ (Bounds.valid (positive p) w x)) :
    Proof Δ (nonzeroTerm (.unary p x)) :=
  needLive (liveEq (posEq p x) (needLive h))

def mask (w : Term n) (h : Proof Δ (nonzeroTerm (.unary p x))) :
    Proof Δ (Bounds.valid (positive p) w x) := by
  have e := (posEq p x).eqTrans (passLive (y := .one) h)
  exact TreeScan.scopedBy (liveEq e.symmEq (.succNotZero _)) (TreeScan.replaceBound
    (.refl _) e.symmEq (withinOf ((succAdd .zero w).eqTrans (mapOne .succ (zeroAdd w)))))

def transfer (e : Proof Δ (.eq (.unary p x) (.unary q y)))
    (h : Proof Δ (Bounds.valid (positive p) w x)) :
    Proof Δ (Bounds.valid (positive q) w y) := mask _ (liveEq e (unmask h))

def bothAt (e : Proof Δ (.eq (.unary p a) (joinValue (.unary q x) (.unary q y))))
    (ok : Proof Δ (Bounds.valid (positive p) w a)) :
    Proof Δ (.conj (Bounds.valid (positive q) w x) (Bounds.valid (positive q) w y)) := by
  have h := liveEq e (unmask ok)
  have l := needLive h
  have r := needLive (liveEq (passLive
    (y := .ternary .ifZero (.unary q y) .zero (TreeScan.larger (.unary q x) (.unary q y))) l) h)
  exact .conjIntro (mask _ l) (mask _ r)

end TimeTravelZF.Arithmetic.Certificate.TupleSyntax