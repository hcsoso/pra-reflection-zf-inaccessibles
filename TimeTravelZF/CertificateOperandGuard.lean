import TimeTravelZF.CertificateOperandBinary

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

namespace Compute
open TreeScan.Travel (fst snd pair)
open TreeScan.Travel.Agreement hiding project
open Path.ArithmeticRead.Traverse (call callEq five firstArg lastArg)
open Translation (fromTail fromLeft fromRight leftAt rightAt)
open Script.Scan (scopeValue)
open Descent (bump bumpZero bumpNext normalize give take)
variable {e s q : Term n}

def index (e : Term n) := fst (Path.ArithmeticRead.Traverse.depth e)
def ticket (e : Term n) := snd (Path.ArithmeticRead.Traverse.depth e)
def available (w g i p f y : Term n) :=
  Formula.conj (envOk w g) (.conj (expression w f) (.conj (expression w y)
    (checked p w g (Matching.linksAt f y i))))
def ready (e : Term n) :=
  available (Path.ArithmeticRead.Traverse.base e) (Path.ArithmeticRead.Traverse.context e) (index e) (ticket e) (firstArg e) (lastArg e)
def output (a e : Term n) := goal a (firstArg e) (lastArg e)
def done (e a p : Term n) := checked p (Path.ArithmeticRead.Traverse.base e) (Path.ArithmeticRead.Traverse.context e) (output a e)
def Guard (e a : Term n) := Formula.conj (ready e) (inTerm (index e) a)

def leaf (e x : Term n) := Guard e (cons .zero x)
def constant (e : Term n) := Guard e (cons .one .zero)
def single (e a p : Term n) :=
  Formula.conj (Guard e (cons (.numeral 2) a)) (done e a p)
def double (j : Nat) (e a p b q : Term n) :=
  Formula.conj (Guard e (split (.numeral j) a b)) (.conj (done e a p) (done e b q))

def leafRow (h : Proof Δ (leaf e x)) :
    Row Δ (Path.ArithmeticRead.Traverse.base e) (Path.ArithmeticRead.Traverse.context e) (output (cons .zero x) e) :=
  Operand.varRow h.conjLeft.conjLeft h.conjLeft.conjRight.conjLeft
    h.conjLeft.conjRight.conjRight.conjLeft h.conjRight ⟨_,h.conjLeft.conjRight.conjRight.conjRight⟩

def constantRow (h : Proof Δ (constant e)) :
    Row Δ (Path.ArithmeticRead.Traverse.base e) (Path.ArithmeticRead.Traverse.context e) (output (cons .one .zero) e) :=
  Operand.zeroRow h.conjLeft.conjLeft h.conjLeft.conjRight.conjLeft h.conjRight _

def singleRow (h : Proof Δ (single e a p)) :
    Row Δ (Path.ArithmeticRead.Traverse.base e) (Path.ArithmeticRead.Traverse.context e) (output (cons (.numeral 2) a) e) :=
  Operand.succRow h.conjLeft.conjLeft.conjLeft h.conjLeft.conjLeft.conjRight.conjLeft
    h.conjLeft.conjLeft.conjRight.conjRight.conjLeft h.conjLeft.conjRight ⟨_,h.conjRight⟩

def addRow (h : Proof Δ (double 3 e a p b q)) :
    Row Δ (Path.ArithmeticRead.Traverse.base e) (Path.ArithmeticRead.Traverse.context e) (output (split (.numeral 3) a b) e) :=
  Operand.addRow h.conjLeft.conjLeft.conjLeft h.conjLeft.conjLeft.conjRight.conjLeft
    h.conjLeft.conjLeft.conjRight.conjRight.conjLeft h.conjLeft.conjRight
    ⟨_,h.conjRight.conjLeft⟩ ⟨_,h.conjRight.conjRight⟩

def mulRow (h : Proof Δ (double 4 e a p b q)) :
    Row Δ (Path.ArithmeticRead.Traverse.base e) (Path.ArithmeticRead.Traverse.context e) (output (split (.numeral 4) a b) e) :=
  Operand.mulRow h.conjLeft.conjLeft.conjLeft h.conjLeft.conjLeft.conjRight.conjLeft
    h.conjLeft.conjLeft.conjRight.conjRight.conjLeft h.conjLeft.conjRight
    ⟨_,h.conjRight.conjLeft⟩ ⟨_,h.conjRight.conjRight⟩

end Compute

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode