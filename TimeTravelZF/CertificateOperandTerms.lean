import TimeTravelZF.CertificateDenialSite

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Operand
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open TreeScan (tagTerm joinCode)
open TreeScan.Library.Eval (atCode)
open TreeScan
open TreeScan.Library
open Path (component componentOk unary fromEnv)
open Path.ArithmeticRead (directValid)
open SourceProgram.Checked (quotedTerm quotedPair quotedOk normalized runOk)
open Script.Scan (needLive nonzeroTerm liveEq)
open ArityProgram (termArity)
open Bounds (inTerm)
open Translation (split)
open Walk (Action)
open Template (pairMove)
variable {f t u v z : Term n}

def projected (a y : Term n) := Action.term (.inst y) .zero (TupleSyntax.arithmetic a .zero)

def slot (i y : Term n) :
    Proof Δ (.eq (projected (cons .zero i) y) (component i y)) :=
  Path.rootRead i y

def zero (y : Term n) :
    Proof Δ (.eq (projected (cons .one .zero) y) zeroCode) :=
  (Template.Root.congr (.inst y) .zero (TupleSyntax.zeroEq .zero)).eqTrans
    (Template.Root.fixedZero _ _)

def successor (a y : Term n) :
    Proof Δ (.eq (projected (cons (.numeral 2) a) y) (unary .succ (projected a y))) :=
  (Template.Root.congr (.inst y) .zero (TupleSyntax.succEq a .zero)).eqTrans
    (Path.unaryAction .succ _ (.refl _))

def binary (a b t y : Term n) (op : Program 2)
    (h : Proof Δ (.eq (TupleSyntax.arithmetic t .zero)
      (TupleSyntax.bin (program op) (TupleSyntax.arithmetic a .zero) (TupleSyntax.arithmetic b .zero)))) :
    Proof Δ (.eq (projected t y)
      (TupleSyntax.bin (program op) (projected a y) (projected b y))) :=
  (Template.Root.congr (.inst y) .zero h).eqTrans (Path.ArithmeticRead.binAction _ _ (.refl _) (.refl _))

def evaluated (a f : Term n) := TupleSyntax.bin (program numberValue) (quotedTerm a) f
def goal (a f y : Term n) := equals (evaluated a f) (projected a y)
def quoteOk (w : Term n) (h : Proof Δ (inTerm i a)) : Proof Δ (expression w (quotedTerm a)) :=
  runOk w (quotedOk (needLive h))

def evaluatedOk (hf : Proof Δ (expression w f)) (h : Proof Δ (inTerm i a)) :
    Proof Δ (expression w (evaluated a f)) :=
  appTwo numberValue (quoteOk w h) hf

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode