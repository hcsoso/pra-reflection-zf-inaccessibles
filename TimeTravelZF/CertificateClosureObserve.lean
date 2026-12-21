import TimeTravelZF.CertificateOperandFacts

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

def observed (x f : Term n) := fact (.binary (Partial.Walk.run true) x f)

def hypotheses (j : Nat) (z a b f : Term n) :=
  Formula.conj (.eq z (joinCode j a b)) (.conj (known a f) (known b f))

def readSame (h : Proof Δ (hypotheses 6 z a b f)) (v : Proof Δ (observed z f)) :
    Proof Δ (.eq (atCode a f) (atCode b f)) :=
  Truth.readEq (Truth.change (compareAt 6 (.inl rfl) h.conjLeft h.conjRight.conjLeft
    h.conjRight.conjRight) v)

def writeSame (h : Proof Δ (hypotheses 6 z a b f))
    (v : Proof Δ (.eq (atCode a f) (atCode b f))) : Proof Δ (observed z f) :=
  Truth.change (compareAt 6 (.inl rfl) h.conjLeft h.conjRight.conjLeft
    h.conjRight.conjRight).symmEq (Truth.equal v)

def readLess (h : Proof Δ (hypotheses 7 z a b f)) (v : Proof Δ (observed z f)) :
    Proof Δ (testLess (atCode a f) (atCode b f)) :=
  diffLive (Truth.readLt (Truth.change (compareAt 7 (.inr rfl) h.conjLeft h.conjRight.conjLeft
    h.conjRight.conjRight) v))

def writeLess (h : Proof Δ (hypotheses 7 z a b f))
    (v : Proof Δ (testLess (atCode a f) (atCode b f))) : Proof Δ (observed z f) :=
  Truth.change (compareAt 7 (.inr rfl) h.conjLeft h.conjRight.conjLeft
    h.conjRight.conjRight).symmEq (Truth.strict (bigger v))

def iffLaw (A B : Formula n) := Formula.conj (.imp A B) (.imp B A)
def condition (j : Nat) (P : Formula 4) :=
  Formula.imp (hypotheses j (.var 0) (.var 1) (.var 2) (.var 3))
    (iffLaw (observed (.var 0) (.var 3)) P)

def sameLaw : Proof [] (condition 6 (.eq (atCode (.var 1) (.var 3)) (atCode (.var 2) (.var 3)))) :=
  .impIntro (.conjIntro
    (.impIntro (readSame (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
    (.impIntro (writeSame (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def lessLaw : Proof [] (condition 7 (testLess (atCode (.var 1) (.var 3)) (atCode (.var 2) (.var 3)))) :=
  .impIntro (.conjIntro
    (.impIntro (readLess (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
    (.impIntro (writeLess (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

end Closure

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode