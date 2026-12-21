import TimeTravelZF.CertificateWitnessAtom

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}

open TreeScan.Travel (fst snd pair)
open Walk (Action)
open Recover (fresh)
open Descent (room normalize give take source depth bump bumpNext bumpZero keyEq)

def atomCase (h : Proof Δ (atoms.output y d a)) :
    Proof Δ (forms.output y d (cons .zero a)) :=
  (formMove d fresh (formMove (.unary .succ d) (up y)
    (TupleSyntax.atomEq a (.unary .succ d)))).eqTrans
      (h.eqTrans (formMove (.unary .succ d) y (TupleSyntax.atomEq a _)).symmEq)

def negCase (h : Proof Δ (forms.output y d a)) :
    Proof Δ (forms.output y d (cons .one a)) :=
  (readNeg true d fresh (up y) a).eqTrans
    ((Template.pairMove 3 h (.refl bottom)).eqTrans
      ((formMove (.unary .succ d) y (TupleSyntax.negEq a _)).eqTrans
        (negateAction _ (d := .unary .succ d) (.refl _))).symmEq)

def andCase (l : Proof Δ (forms.output y d a)) (r : Proof Δ (forms.output y d b)) :
    Proof Δ (forms.output y d (Translation.split (.numeral 2) a b)) :=
  (readAnd true d fresh (up y) a b).eqTrans ((Template.pairMove 2 l r).eqTrans
    ((formMove (.unary .succ d) y (TupleSyntax.andEq a b _)).eqTrans
      (Action.connective _ 1 (by decide) (by decide) _ _ _)).symmEq)

def exCase (h : Proof Δ (forms.output y (.unary .succ d) a)) :
    Proof Δ (forms.output y d (cons (.numeral 3) a)) :=
  (readEx true d fresh (up y) a).eqTrans
    ((mapTwo .nodeCode (.refl (.numeral 5)) h).eqTrans
      ((formMove (.unary .succ d) y (TupleSyntax.exEq a _)).eqTrans
        (Action.binder _ 4 (by decide) _ _)).symmEq)

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen