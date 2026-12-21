import TimeTravelZF.CertificateClosureLinks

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

def actual (u z : Term n) :=
  Pattern.form (fun _ => slots u z) (holds (.var 0) (.var 1))
def atSource (u a : Term n) := actual u (value a)

def factAt (t : Term n) :=
  Pattern.form (fun _ => Fin.cases t Fin.elim0) (fact (.var (n := 1) 0))

theorem reduceFact {m : Nat} (σ : Pattern.Slots n m) (t : Term m) :
    Pattern.form σ (fact t) = factAt (Pattern.expr (σ 0) t) := by
  rfl

theorem actualEq (u z : Term n) : actual u z = report z (Matching.numbers u) := by
  unfold actual report holds observed
  refine (reduceFact (m := 2) (fun _ => slots u z) (Partial.Walk.code (.var 0) (.var 1))).trans ?_
  exact (reduceFact (m := 2) (fun _ => slots z (Matching.numbers u))
    (.binary (Partial.Walk.run true) (.var 0) (.var 1))).symm

def actualOk (hu : Proof Δ (expression w u)) (hz : Proof Δ (expression w z)) :
    Proof Δ (well w (actual u z)) := by
  rw [actualEq]
  exact reportOk hz (Matching.numbersOk hu)

def closeTerm (d : Input Δ w g i f y) (ok : Proof Δ (inTerm i a)) :
    Row Δ w g (conclusion a f) :=
  Compute.closure d.ctx d.frame d.tuple ok d.links

def sameAt (d : Input Δ w g i (Matching.numbers u) y)
    (ok : Proof Δ (inForm i (same a b))) :
    IffRows Δ w g (atSource u (same a b)) (eqFact a b (Matching.numbers u)) := by
  rw [atSource,actualEq]
  have atom := Bounds.transport (Bounds.atomicArity _) ok
  have parts := Bounds.splitAt (Bounds.sameArity a b) atom
  let q := SourceProgram.Checked.equalRow (fromEnv d.ctx) (needLive ok)
  exact sameLink d.ctx (valueOk _ _) (quoteOk w parts.conjLeft)
    (quoteOk w parts.conjRight) d.frame q (closeTerm d parts.conjLeft) (closeTerm d parts.conjRight)

def sameRead (d : Input Δ w g i (Matching.numbers u) y)
    (ok : Proof Δ (inForm i (same a b))) (h : Row Δ w g (atSource u (same a b))) :
    Row Δ w g (Path.ArithmeticRead.Logic.Machine.truth (same a b) y) :=
  (d.sameRows ok).forward d.ctx ((sameAt d ok).forward d.ctx h)

def sameWrite (d : Input Δ w g i (Matching.numbers u) y)
    (ok : Proof Δ (inForm i (same a b)))
    (h : Row Δ w g (Path.ArithmeticRead.Logic.Machine.truth (same a b) y)) :
    Row Δ w g (atSource u (same a b)) :=
  (sameAt d ok).backward d.ctx ((d.sameRows ok).backward d.ctx h)

def smallerAt (d : Input Δ w g i (Matching.numbers u) y)
    (ok : Proof Δ (inForm i (smaller a b))) :
    IffRows Δ w g (atSource u (smaller a b)) (ltFact a b (Matching.numbers u)) := by
  rw [atSource,actualEq]
  have atom := Bounds.transport (Bounds.atomicArity _) ok
  have parts := Bounds.splitAt (Bounds.lessArity a b) atom
  let q := SourceProgram.Checked.lessRow (fromEnv d.ctx) (needLive ok)
  exact lessLink d.ctx (valueOk _ _) (quoteOk w parts.conjLeft)
    (quoteOk w parts.conjRight) d.frame q (closeTerm d parts.conjLeft) (closeTerm d parts.conjRight)

def smallerRead (d : Input Δ w g i (Matching.numbers u) y)
    (ok : Proof Δ (inForm i (smaller a b))) (h : Row Δ w g (atSource u (smaller a b))) :
    Row Δ w g (Path.ArithmeticRead.Logic.Machine.truth (smaller a b) y) :=
  (d.smallerRows ok).forward d.ctx ((smallerAt d ok).forward d.ctx h)

def smallerWrite (d : Input Δ w g i (Matching.numbers u) y)
    (ok : Proof Δ (inForm i (smaller a b)))
    (h : Row Δ w g (Path.ArithmeticRead.Logic.Machine.truth (smaller a b) y)) :
    Row Δ w g (atSource u (smaller a b)) :=
  (smallerAt d ok).backward d.ctx ((d.smallerRows ok).backward d.ctx h)

end Closure

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode