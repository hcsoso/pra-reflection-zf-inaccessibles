import TimeTravelZF.CertificateOperandScan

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

open TreeScan.Travel.Inputs (Test.code Test.correct)

def result (a e : Term n) := done e a (run a e)
def law (a e : Term n) := Formula.imp (Guard e a) (result a e)
def schema := law (.var (n := 2) 0) (.var 1)
def test := normalize (TreeScan.Travel.Inputs.Test.code schema)
def prior (a e : Term n) := Prefix.below test a e

theorem plain : QuantifierFree schema :=
  .imp (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))
    (.imp (.eq _ _) .falsum)) (.eq _ _)

theorem specialized (a e : Term n) : schema.subst (slots a e) = law a e := by
  simp only [schema,law,result,Formula.subst,subGuard,subDone,run,Term.subst_binary,Term.subst]
  rfl

def encode (h : Proof Δ (law a e)) : Proof Δ (Prefix.holds test a e) := by
  rw [← specialized] at h
  exact give ((TreeScan.Travel.Inputs.Test.correct _ plain).give h)

def decode (h : Proof Δ (Prefix.holds test a e)) : Proof Δ (law a e) := by
  rw [← specialized]
  exact (TreeScan.Travel.Inputs.Test.correct _ plain).take (take h)

def use (h : Proof Δ (prior a e)) (v : Proof Δ (ready e))
    (lt : Proof Δ (lower a (.unary .succ b))) (ok : Proof Δ (inTerm (index e) b)) :
    Proof Δ (result b e) :=
  (decode (Prefix.get _ h lt)).impElim (.conjIntro v ok)

def codeEq (h : Proof Δ (.eq p q)) (r : Proof Δ (done e a q)) :
    Proof Δ (done e a p) :=
  (mapOne (course Base.proofStep) h).eqTrans r

def outputEq (e : Term n) (h : Proof Δ (.eq a b)) :
    Proof Δ (.eq (output a e) (output b e)) := by
  have left := SourceProgram.Checked.runMove (mapTwo SourceProgram.termP h (.refl .zero))
  have l := mapTwo .nodeCode (.refl .one) (mapTwo .nodeCode (.refl (.numeral 2))
    (mapTwo .nodeCode (.refl (.numeral (program numberValue)))
      (mapTwo .nodeCode left (.refl (cons (firstArg e) .zero)))))
  have r := Template.Root.congr (.inst (lastArg e)) .zero (mapTwo Projected.termP h (.refl .zero))
  exact pairMove 2 (pairMove 1 l r) (closeMove (firstArg e) h)

def move (h : Proof Δ (.eq a b)) (v : Proof Δ (result b e)) : Proof Δ (result a e) :=
  codeEq (mapTwo (scan step) h (.refl e))
    (v.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (outputEq e h).symmEq)))

end Compute

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode