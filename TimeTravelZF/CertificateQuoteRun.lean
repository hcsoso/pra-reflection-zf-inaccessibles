import TimeTravelZF.CertificateQuoteFormCheck

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Descent (Spec room)
open Script.Scan (passLive needZero)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}


open Inaccessible.Induction
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
set_option maxHeartbeats 1000000


open Template (Row)
open Template.Unfold (arity symbol vector applyRead finish skip hit mapped grow empty)
open Base.Equations (result rows)

def args0 : Term n := cons zeroCode (cons zeroCode .zero)
def run (a : Term n) := appCode (.numeral 2) a args0
def combine (j : Nat) (x y : Term n) :=
  appCode (.numeral 2) (.numeral j) (cons x (cons y .zero))

def resultEq (j : Nat) (x y : Term n) :
    Proof Δ (.eq (.binary result (run (code j x y)) (.numeral 2))
      (combine j (run x) (run y))) := by
  let u := code j x y
  let w : Term n := .numeral 2
  have fn := Template.Unfold.symbol (Δ := Δ) w u args0 2
  have e := MP.right fn
  have rest := MP.right e
  have m := (grow (Δ := Δ) w args0 x (cons y .zero)).eqTrans
    (mapTwo .nodeCode (.refl _) ((grow w args0 y .zero).eqTrans
      (mapTwo .nodeCode (.refl _) (empty _ _))))
  have row := (binaryComp rows _ _ _ (MP.right rest)
    (pairAt (arity w u args0 2) (Template.Unfold.vector w u args0 2))).eqTrans m
  have out := applyRead (MP.left e) (MP.left rest) row
  exact finish (j := 2) (skip (by decide : 0 < 2) (skip (by decide : 1 < 2)
    (hit (MP.left fn) out)))

def runOk (w : Term n) (h : Proof Δ (ok x)) : Proof Δ (expression w (run x)) :=
  applicationOk h (consArgs (Assembly.literalOk w) (consArgs (Assembly.literalOk w) (nilArgs w)))

variable {g : Term n}

def composeRow (ctx : Proof Δ (envOk w g)) (p : Program 2)
    (l : Proof Δ (ok x)) (r : Proof Δ (ok y)) :
    Row Δ w g (equals (run (code (program p) x y)) (combine (program p) (run x) (run y))) :=
  ⟨_,equationRow ctx (runOk _ (JournalCode.twoOk (fixedSymbol p) l r))
    (appTwo p (runOk _ l) (runOk _ r)) (resultEq _ x y)⟩

def tagValue (j : Nat) (a : Term n) :=
  combine (program .nodeCode) (run (.numeral (program (Source.Quote.lit j)))) a

def tagRow (ctx : Proof Δ (envOk w g)) (j : Nat) (l : Proof Δ (ok x)) :
    Row Δ w g (equals (run (taggedAt j x)) (tagValue j (run x))) :=
  composeRow ctx .nodeCode (fixedSymbol (Source.Quote.lit j)) l

def runMove (e : Proof Δ (.eq x y)) : Proof Δ (.eq (run x) (run y)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e (.refl _)))

def expose (h : Proof Δ (nonzeroTerm (.unary formulaArity x))) :
    Proof Δ (.eq (value x) (run (.binary formP x .zero))) :=
  runMove (expand h)

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked