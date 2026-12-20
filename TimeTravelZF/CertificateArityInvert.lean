import TimeTravelZF.CertificateArityFormula

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Bounds
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)

def fitsWidth (w a : Term n) := nonzeroTerm (scopeValue w a)
def valid (p : Program 1) (w x : Term n) := fitsWidth w (.unary p x)
def inTerm := @valid n termArity
def inAtom := @valid n atomArity
def inForm := @valid n formulaArity

def transport (e : Proof Δ (.eq x y)) (ok : Proof Δ (fitsWidth w x)) : Proof Δ (fitsWidth w y) :=
  TreeScan.scopedBy (liveEq e (needLive ok))
    (TreeScan.replaceBound (.refl _) e (TreeScan.slotBound ok))

def initial (ok : Proof Δ (Uniform.admissible w x)) : Proof Δ (inForm w x) := by
  let ρ := slots w x
  have l : Proof Δ (.eq (.app (.proj 0) ρ) w) := .equation (.proj 0 ρ)
  have r : Proof Δ (.eq (.app (.proj 1) ρ) x) := .equation (.proj 1 ρ)
  have u := unaryComp formulaArity _ ρ r
  have t := unaryComp .succ _ ρ (unaryComp .succ _ ρ l)
  have z : Proof Δ (.eq (.app (.zero 2) ρ) .zero) := .equation (.zero ρ)
  have e := ternaryComp .ifZero _ _ _ ρ u z
    (ternaryComp .ifZero _ _ _ ρ (binaryComp .sub _ _ ρ t u) z (constantAt 1 ρ))
  exact liveEq (ok.symmEq.eqTrans e) (.succNotZero .zero)

def variableBound (ok : Proof Δ (inTerm w (cons .zero x))) :
    Proof Δ (lower w (.unary .succ x)) := by
  have e := TreeScan.slotBound (transport (varEq x) ok)
  exact TreeScan.withinFromSub ((subBoth _ _).symmEq.eqTrans
    ((mapTwo .sub (.refl _) e.symmEq).eqTrans (subBound _ _)))

def literalBound (ok : Proof Δ (inTerm w (cons .one x))) : Proof Δ (.eq x .zero) :=
  Script.Scan.needZero (needLive (transport (literalEq x) ok))

def childBound (ok : Proof Δ (inForm w (cons (.numeral 3) x))) :
    Proof Δ (inForm (.unary .succ w) x) := by
  have e := transport (existentialArity x) ok
  have positive := TreeScan.bodyLive (needLive e)
  exact TreeScan.scopedBy positive (TreeScan.extendBound
    (TreeScan.incBound (TreeScan.slotBound e)) (TreeScan.bodyBound positive))

def splitAt {p : Program 1}
    (eq : Proof Δ (.eq a (joinValue (.unary p x) (.unary p y))))
    (ok : Proof Δ (fitsWidth w a)) :
    Proof Δ (.conj (valid p w x) (valid p w y)) :=
  TreeScan.splitBound (transport eq ok)

end TimeTravelZF.Arithmetic.Certificate.Bounds