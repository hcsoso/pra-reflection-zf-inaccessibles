import TimeTravelZF.CertificateArityTerm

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

def atomJoin (i x y : Term n) :
    Proof Δ (reads (rowStep atomRows) (combine (termArity.apply₁ leftField)
      (termArity.apply₁ rightField)) (Translation.split i x y)
      (joinValue (.unary termArity x) (.unary termArity y))) :=
  combined (unaryComp termArity _ _ (fstAt _ _ _ _)) (unaryComp termArity _ _ (sndAt _ _ _ _))

def sameArity (x y : Term n) :
    Proof Δ (.eq (.unary atomArity (Translation.split .zero x y))
      (joinValue (.unary termArity x) (.unary termArity y))) :=
  branch atomRows 0 _ (atomJoin _ _ _)
def lessArity (x y : Term n) :
    Proof Δ (.eq (.unary atomArity (Translation.split .one x y))
      (joinValue (.unary termArity x) (.unary termArity y))) :=
  branch atomRows 1 _ (atomJoin _ _ _)

def atomicArity (x : Term n) :
    Proof Δ (.eq (.unary formulaArity (cons .zero x)) (.unary atomArity x)) :=
  branch formRows 0 _ (unaryComp atomArity field _ (MP.right (root _ _)))

def negativeArity (x : Term n) :
    Proof Δ (.eq (.unary formulaArity (cons .one x)) (.unary formulaArity x)) :=
  branch formRows 1 _ (oneChild _ _ _)

def andArity (x y : Term n) :
    Proof Δ (.eq (.unary formulaArity (Translation.split (.numeral 2) x y))
      (joinValue (.unary formulaArity x) (.unary formulaArity y))) :=
  branch formRows 2 _ (twoChildren _ _ _ _)

def existentialArity (x : Term n) :
    Proof Δ (.eq (.unary formulaArity (cons (.numeral 3) x))
      (boundArity (.unary formulaArity x))) := by
  let s := rowStep formRows
  let z := cons (.numeral 3) x
  let ρ := atRow s z
  have e := oneChild (Δ := Δ) s (.numeral 3) x
  exact branch formRows 3 x (ternaryComp .ifZero _ _ _ ρ
    (binaryComp .sub _ _ ρ (constantAt 2 ρ) e) (unaryComp .pred _ ρ e) e)

end TimeTravelZF.Arithmetic.Certificate.Bounds