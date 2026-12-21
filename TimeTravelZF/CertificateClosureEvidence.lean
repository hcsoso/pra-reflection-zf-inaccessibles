import TimeTravelZF.CertificateClosureAtoms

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

open Bounds (inForm)
open TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Compare (Input same smaller eqFact ltFact data)
open Path.ArithmeticRead.Logic.Machine.Denied (Challenge)
open SourceProgram (value valueOk)
variable {L : HistoryInduction.Language}

def agrees (u f z x : Term n) :=
  Formula.eq (Partial.Walk.code u f) (Partial.Walk.code z x)

def linked (u f z x : Term n) :=
  Pattern.form (fun _ => four u f z x) (agrees (.var 0) (.var 1) (.var 2) (.var 3))

def transferLaw : Proof (n := 4) []
    (.imp (agrees (.var 0) (.var 1) (.var 2) (.var 3))
      (.imp (holds (.var 0) (.var 1)) (holds (.var 2) (.var 3)))) :=
  .impIntro (.impIntro (Truth.change (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def readLinked (ctx : Proof Δ (envOk w g)) (hu : Proof Δ (expression w u))
    (hf : Proof Δ (expression w f)) (hz : Proof Δ (expression w z))
    (hx : Proof Δ (expression w x)) (e : Row Δ w g (linked u f z x))
    (h : Row Δ w g (actual u f)) : Row Δ w g (actual z x) := by
  let v := directValid (fourOk hu hf hz hx)
  let r := Template.Standard.applyFixed v (fromEnv ctx) transferLaw
  have out := actualOk hz hx
  have mid := arrowOk (actualOk hu hf) out
  exact ⟨_,applyRow ctx out (applyRow ctx mid r.check e.check) h.check⟩

structure Evidence (Δ : List (Formula n)) (w g u f z a : Term n) where
  frame : Proof Δ (expression w u)
  formula : Proof Δ (expression w f)
  agreement : Row Δ w g (linked u f z (value a))
  fact : Row Δ w g (actual u f)

def Evidence.transfer (h : Evidence Δ w g u f z a)
    (c : Challenge Δ w g z y i a) : Row Δ w g (atSource z a) :=
  readLinked c.ctx h.frame h.formula c.frame (valueOk _ _) h.agreement h.fact

def refuteSame (c : Challenge Δ w g z y i (same a b))
    (h : Evidence Δ w g u f z (same a b)) : Template.HistoryRow L Δ w g bottom :=
  c.finish (sameRead (data c) c.scope (h.transfer c)) L

def refuteSmaller (c : Challenge Δ w g z y i (smaller a b))
    (h : Evidence Δ w g u f z (smaller a b)) : Template.HistoryRow L Δ w g bottom :=
  c.finish (smallerRead (data c) c.scope (h.transfer c)) L

end Closure

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode