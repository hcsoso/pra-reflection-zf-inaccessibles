import TimeTravelZF.CertificateClosureReport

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

open TreeScan.Travel.Agreement.ProofTree.Depth
open Path.ArithmeticRead.Logic (Link less testLess lessOk rawLess normalizeLess)
open Compare (IffRows)

def sameLink (ctx : Proof Δ (envOk w g))
    (hz : Proof Δ (expression w z)) (ha : Proof Δ (expression w a))
    (hb : Proof Δ (expression w b)) (hf : Proof Δ (expression w f))
    (q : Row Δ w g (normalized 6 z (joined a b))) (l : Row Δ w g (claim a f))
    (r : Row Δ w g (claim b f)) :
    IffRows Δ w g (report z f) (equals (atValue a f) (atValue b f)) := by
  let v := directValid (fourOk hz ha hb hf)
  let law := Template.Standard.applyFixed v (fromEnv ctx) sameLaw
  have out := equalsOk (appTwo numberValue ha hf) (appTwo numberValue hb hf)
  exact useLaw ctx (claimOk ha hf) (claimOk hb hf) (reportOk hz hf) out law
    (taggedOk 6 hz ha hb) q l r

def lessLink (ctx : Proof Δ (envOk w g))
    (hz : Proof Δ (expression w z)) (ha : Proof Δ (expression w a))
    (hb : Proof Δ (expression w b)) (hf : Proof Δ (expression w f))
    (q : Row Δ w g (normalized 7 z (joined a b))) (l : Row Δ w g (claim a f))
    (r : Row Δ w g (claim b f)) :
    IffRows Δ w g (report z f) (less (atValue a f) (atValue b f)) := by
  let v := directValid (fourOk hz ha hb hf)
  let law := Template.Standard.applyFixed v (fromEnv ctx) lessLaw
  have out := lessOk (appTwo numberValue ha hf) (appTwo numberValue hb hf)
  have zero := Template.Standard.zero (Δ := Δ) (Path.ArithmeticRead.direct (four z a b f))
  have e := normalizeLess (atValue a f) (atValue b f) zero
  let rows := useLaw ctx (claimOk ha hf) (claimOk hb hf) (reportOk hz hf)
    (Translation.moveWell e out) law (taggedOk 7 hz ha hb) q l r
  exact rows.cast e.symmEq

end Closure

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode