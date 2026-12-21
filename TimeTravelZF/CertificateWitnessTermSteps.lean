import TimeTravelZF.CertificateWitnessDispatch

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

open TupleSyntax (bin)

def binMove (f : Program 2) (l : Proof Δ (.eq a x)) (r : Proof Δ (.eq b y)) :
    Proof Δ (.eq (bin (program f) a b) (bin (program f) x y)) :=
  appMove _ _ (mapTwo .nodeCode l (mapTwo .nodeCode r (.refl _)))

def zeroCase (y d : Term n) : Proof Δ (terms.output y d (cons .one .zero)) :=
  (zeroRead true d fresh (up y)).eqTrans
    ((Template.Root.congr (.inst y) (.unary .succ d) (TupleSyntax.zeroEq _)).eqTrans
      (Template.Root.fixedZero _ _)).symmEq

def succCase (h : Proof Δ (terms.output y d a)) :
    Proof Δ (terms.output y d (cons (.numeral 2) a)) :=
  (succRead true d fresh (up y) a).eqTrans ((unaryMove .succ h).eqTrans
    ((Template.Root.congr (.inst y) (.unary .succ d) (TupleSyntax.succEq a _)).eqTrans
      (unaryAction .succ _ (.refl _))).symmEq)

def binaryCase (f : Program 2) (l : Proof Δ (terms.output y d a)) (r : Proof Δ (terms.output y d b))
    (e : ∀ j, Proof Δ (.eq (TupleSyntax.arithmetic z j)
      (bin (program f) (TupleSyntax.arithmetic a j) (TupleSyntax.arithmetic b j)))) :
    Proof Δ (terms.output y d z) :=
  (binaryRead true d fresh (up y) a b z f e).eqTrans ((binMove f l r).eqTrans
    ((Template.Root.congr (.inst y) (.unary .succ d) (e _)).eqTrans
      (binAction _ _ (.refl _) (.refl _))).symmEq)

def addCase (l : Proof Δ (terms.output y d a)) (r : Proof Δ (terms.output y d b)) :
    Proof Δ (terms.output y d (Translation.split (.numeral 3) a b)) :=
  binaryCase .add l r (TupleSyntax.addEq _ _)

def mulCase (l : Proof Δ (terms.output y d a)) (r : Proof Δ (terms.output y d b)) :
    Proof Δ (terms.output y d (Translation.split (.numeral 4) a b)) :=
  binaryCase .mul l r (TupleSyntax.mulEq _ _)

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen