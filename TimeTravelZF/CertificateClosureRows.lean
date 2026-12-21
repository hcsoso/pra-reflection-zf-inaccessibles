import TimeTravelZF.CertificateClosureUnary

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

namespace Closure
open TreeScan.Library.Partial (protectSlot zeroSlot)
open TreeScan.Library.Partial.Walk (code)
open TreeScan.Travel.Agreement.ProofTree.Depth.Truth (fact holds cmp)

def addAt (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) (hf : Proof Δ (expression w f))
    (q : Row Δ w g (normalized 3 x (TupleSyntax.bin (program .pairCode) a b)))
    (l : Row Δ w g (claim a f)) (r : Row Δ w g (claim b f)) : Row Δ w g (claim x f) := by
  let v := directValid (fourOk hx ha hb hf)
  let law := Template.Standard.applyFixed v (fromEnv ctx) addLaw
  have out := claimOk hx hf
  have last := arrowOk (claimOk hb hf) out
  have mid := arrowOk (claimOk ha hf) last
  have step := applyRow ctx last (applyRow ctx mid law.check q.check) l.check
  exact ⟨_,applyRow ctx out step r.check⟩

def mulAt (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) (hf : Proof Δ (expression w f))
    (q : Row Δ w g (normalized 4 x (TupleSyntax.bin (program .pairCode) a b)))
    (l : Row Δ w g (claim a f)) (r : Row Δ w g (claim b f)) : Row Δ w g (claim x f) := by
  let v := directValid (fourOk hx ha hb hf)
  let law := Template.Standard.applyFixed v (fromEnv ctx) mulLaw
  have out := claimOk hx hf
  have last := arrowOk (claimOk hb hf) out
  have mid := arrowOk (claimOk ha hf) last
  have step := applyRow ctx last (applyRow ctx mid law.check q.check) l.check
  exact ⟨_,applyRow ctx out step r.check⟩

def varRow (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (ok : Proof Δ (inTerm i (cons .zero x))) : Row Δ w g (conclusion (cons .zero x) f) :=
  varAt ctx (quoteOk w ok) (numeralOk w x) hf (SourceProgram.Checked.Literal.variableRow (fromEnv ctx) x)

def zeroRow (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (ok : Proof Δ (inTerm i (cons .one .zero))) : Row Δ w g (conclusion (cons .one .zero) f) :=
  zeroAt ctx (quoteOk w ok) (literalOk w) hf (SourceProgram.Checked.zeroRow (fromEnv ctx) .zero)

def succRow (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (ok : Proof Δ (inTerm i (cons (.numeral 2) a))) (h : Row Δ w g (conclusion a f)) :
    Row Δ w g (conclusion (cons (.numeral 2) a) f) :=
  succAt ctx (quoteOk w ok) (quoteOk w (Bounds.transport (Bounds.nextEq a) ok))
    hf (SourceProgram.Checked.succRow (fromEnv ctx) (needLive ok)) h

def addRow (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (ok : Proof Δ (inTerm i (split (.numeral 3) a b)))
    (l : Row Δ w g (conclusion a f)) (r : Row Δ w g (conclusion b f)) :
    Row Δ w g (conclusion (split (.numeral 3) a b) f) := by
  have both := Bounds.splitAt (Bounds.plusEq a b) ok
  exact addAt ctx (quoteOk w ok) (quoteOk w both.conjLeft) (quoteOk w both.conjRight)
    hf (SourceProgram.Checked.addRow (fromEnv ctx) (needLive ok)) l r

def mulRow (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (ok : Proof Δ (inTerm i (split (.numeral 4) a b)))
    (l : Row Δ w g (conclusion a f)) (r : Row Δ w g (conclusion b f)) :
    Row Δ w g (conclusion (split (.numeral 4) a b) f) := by
  have both := Bounds.splitAt (Bounds.timesEq a b) ok
  exact mulAt ctx (quoteOk w ok) (quoteOk w both.conjLeft) (quoteOk w both.conjRight)
    hf (SourceProgram.Checked.mulRow (fromEnv ctx) (needLive ok)) l r

end Closure

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode