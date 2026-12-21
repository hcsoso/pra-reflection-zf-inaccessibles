import TimeTravelZF.CertificateOperandScope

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
set_option maxHeartbeats 140000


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

def varRow (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (hy : Proof Δ (expression w y)) (ok : Proof Δ (inTerm i (cons .zero x)))
    (h : Row Δ w g (Matching.linksAt f y i)) :
    Row Δ w g (goal (cons .zero x) f y) := by
  have hx := numeralOk (Δ := Δ) w x
  have ht := componentOk x hy
  have v := directValid (fourOk (quoteOk w ok) hx hf ht)
  let r := Template.Standard.applyFixed v (fromEnv ctx) variableLaw
  let q := SourceProgram.Checked.Literal.variableRow (fromEnv ctx) x
  let e := Matching.select (.conjIntro hf hy) ctx h (Bounds.variableBound ok)
  have out := equalsOk (evaluatedOk hf ok) ht
  have mid := arrowOk (Matching.entryOk x (.conjIntro hf hy)) out
  exact Row.cast ⟨_,applyRow ctx out (applyRow ctx mid r.check q.check) e.check⟩
    (pairMove 1 (.refl _) (slot x y).symmEq)

def zeroRow (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (ok : Proof Δ (inTerm i (cons .one .zero))) (y : Term n) :
    Row Δ w g (goal (cons .one .zero) f y) := by
  have hz : Proof Δ (expression w zeroCode) :=
    Assembly.literalOk w
  have valid : ∀ j, Proof Δ (expression w (Matching.headArgs (quotedTerm (cons .one .zero)) zeroCode f j)) :=
    fun j => Fin.cases (quoteOk w ok) (Fin.cases hz (Fin.cases hf (fun k => Fin.elim0 k))) j
  have v := directValid valid
  let r := Template.Standard.applyFixed v (fromEnv ctx) zeroLaw
  let q := SourceProgram.Checked.zeroRow (fromEnv ctx) .zero
  have e := Template.Standard.zero (Δ := Δ)
    (Path.ArithmeticRead.direct (Matching.headArgs (quotedTerm (cons .one .zero)) zeroCode f))
  have out := equalsOk (evaluatedOk hf ok) (moveExpr e hz)
  exact Row.cast ⟨_,applyRow ctx out r.check q.check⟩
    (pairMove 1 (.refl _) (e.eqTrans (zero y).symmEq))


def atValue (x f : Term n) := TupleSyntax.bin (program numberValue) x f

def succAt (ctx : Proof Δ (envOk w g)) (hz : Proof Δ (expression w z))
    (hx : Proof Δ (expression w x)) (hf : Proof Δ (expression w f)) (ht : Proof Δ (expression w t))
    (q : Row Δ w g (normalized 2 z x)) (h : Row Δ w g (equals (atValue x f) t)) :
    Row Δ w g (equals (atValue z f) (unary .succ t)) := by
  have v := directValid (fourOk hz hx hf ht)
  let r := Template.Standard.applyFixed v (fromEnv ctx) successorLaw
  have out := equalsOk (appTwo numberValue hz hf) (appOne .succ ht)
  have mid := arrowOk (equalsOk (appTwo numberValue hx hf) ht) out
  exact ⟨_,applyRow ctx out (applyRow ctx mid r.check q.check) h.check⟩

def succRow (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (hy : Proof Δ (expression w y)) (ok : Proof Δ (inTerm i (cons (.numeral 2) a)))
    (h : Row Δ w g (goal a f y)) :
    Row Δ w g (goal (cons (.numeral 2) a) f y) := by
  have child := Bounds.transport (Bounds.nextEq a) ok
  let q := SourceProgram.Checked.succRow (fromEnv ctx) (needLive ok)
  let r := succAt ctx (quoteOk w ok) (quoteOk w child) hf (projectOk hy child) q h
  exact r.cast (pairMove 1 (.refl _) (successor a y).symmEq)

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode