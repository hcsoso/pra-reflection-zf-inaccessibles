import TimeTravelZF.CertificateOperandUnary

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


def addAt (ctx : Proof Δ (envOk w g)) (hz : Proof Δ (expression w z))
    (hx : Proof Δ (expression w x)) (hb : Proof Δ (expression w b)) (hf : Proof Δ (expression w f))
    (ht : Proof Δ (expression w t)) (hu : Proof Δ (expression w u))
    (q : Row Δ w g (normalized 3 z (TupleSyntax.bin (program .pairCode) x b)))
    (l : Row Δ w g (equals (atValue x f) t)) (r : Row Δ w g (equals (atValue b f) u)) :
    Row Δ w g (equals (atValue z f) (TupleSyntax.bin (program .add) t u)) := by
  have v := directValid (sixOk hz hx hb hf ht hu)
  let law := Template.Standard.applyFixed v (fromEnv ctx) addLaw
  have out := equalsOk (appTwo numberValue hz hf) (appTwo .add ht hu)
  have last := arrowOk (equalsOk (appTwo numberValue hb hf) hu) out
  have mid := arrowOk (equalsOk (appTwo numberValue hx hf) ht) last
  have step := applyRow ctx last (applyRow ctx mid law.check q.check) l.check
  exact ⟨_,applyRow ctx out step r.check⟩

def addRow (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (hy : Proof Δ (expression w y)) (ok : Proof Δ (inTerm i (split (.numeral 3) a b)))
    (l : Row Δ w g (goal a f y)) (r : Row Δ w g (goal b f y)) :
    Row Δ w g (goal (split (.numeral 3) a b) f y) := by
  have both := Bounds.splitAt (Bounds.plusEq a b) ok
  have hl := both.conjLeft
  have hr := both.conjRight
  have t := projectOk hy hl
  have u := projectOk hy hr
  let q := SourceProgram.Checked.addRow (fromEnv ctx) (needLive ok)
  let result := addAt ctx (quoteOk w ok) (quoteOk w hl) (quoteOk w hr) hf t u q l r
  exact result.cast (pairMove 1 (.refl _) (binary a b _ y .add (TupleSyntax.addEq a b .zero)).symmEq)

def mulAt (ctx : Proof Δ (envOk w g)) (hz : Proof Δ (expression w z))
    (hx : Proof Δ (expression w x)) (hb : Proof Δ (expression w b)) (hf : Proof Δ (expression w f))
    (ht : Proof Δ (expression w t)) (hu : Proof Δ (expression w u))
    (q : Row Δ w g (normalized 4 z (TupleSyntax.bin (program .pairCode) x b)))
    (l : Row Δ w g (equals (atValue x f) t)) (r : Row Δ w g (equals (atValue b f) u)) :
    Row Δ w g (equals (atValue z f) (TupleSyntax.bin (program .mul) t u)) := by
  have v := directValid (sixOk hz hx hb hf ht hu)
  let law := Template.Standard.applyFixed v (fromEnv ctx) mulLaw
  have out := equalsOk (appTwo numberValue hz hf) (appTwo .mul ht hu)
  have last := arrowOk (equalsOk (appTwo numberValue hb hf) hu) out
  have mid := arrowOk (equalsOk (appTwo numberValue hx hf) ht) last
  have step := applyRow ctx last (applyRow ctx mid law.check q.check) l.check
  exact ⟨_,applyRow ctx out step r.check⟩

def mulRow (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (hy : Proof Δ (expression w y)) (ok : Proof Δ (inTerm i (split (.numeral 4) a b)))
    (l : Row Δ w g (goal a f y)) (r : Row Δ w g (goal b f y)) :
    Row Δ w g (goal (split (.numeral 4) a b) f y) := by
  have both := Bounds.splitAt (Bounds.timesEq a b) ok
  have hl := both.conjLeft
  have hr := both.conjRight
  have t := projectOk hy hl
  have u := projectOk hy hr
  let q := SourceProgram.Checked.mulRow (fromEnv ctx) (needLive ok)
  let result := mulAt ctx (quoteOk w ok) (quoteOk w hl) (quoteOk w hr) hf t u q l r
  exact result.cast (pairMove 1 (.refl _) (binary a b _ y .mul (TupleSyntax.mulEq a b .zero)).symmEq)

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode