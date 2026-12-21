import TimeTravelZF.CertificateClosureEvidence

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

namespace Archive
open TreeScan.Travel.Agreement.ProofTree (stamp)
open TreeScan.Travel.Agreement.ProofTree.Depth
open TreeScan.Travel.Inputs (Test.correct)
variable {c : Term n}

/-- The two premise checks used by the arithmetic reader are independent
of the table parameters and of the program for the remaining tree. -/
def read (e : Proof Δ (stamp u f x c)) (h : Proof Δ (Deep.ok c)) :
    Proof Δ (holds u f) := by
  have raw := (mapTwo (paramCourse Deep.step) e.symmEq (.refl .zero)).eqTrans h
  have atNode : Proof Δ (Deep.check u f x (Deep.value (lhs c)) (Deep.value (rhs c))) := by
    rw [← Deep.inst]
    exact (TreeScan.Travel.Inputs.Test.correct _ Deep.free).take
      ((Deep.equation _ _ _ _ _ _).symmEq.eqTrans raw)
  exact atNode.conjLeft.conjLeft

def condition : Formula 4 :=
  .conj (stamp (.var 0) (.var 1) (.var 2) (.var 3)) (Deep.ok (.var 3))

def law : Proof (n := 4) [] (.imp condition (holds (.var 0) (.var 1))) :=
  .impIntro (read (.conjLeft (.logical (.premise .zero))) (.conjRight (.logical (.premise .zero))))

def inputs (u f x c : Term n) := Path.ArithmeticRead.direct (four u f x c)
def saved (u f x c : Term n) := Pattern.form (inputs u f x c) condition

def useSaved (ctx : Proof Δ (envOk w g)) (hu : Proof Δ (expression w u))
    (hf : Proof Δ (expression w f)) (hx : Proof Δ (expression w x))
    (hc : Proof Δ (expression w c)) (r : Row Δ w g (saved u f x c)) :
    Row Δ w g (actual u f) := by
  let v := directValid (fourOk hu hf hx hc)
  let h := Template.Standard.applyFixed v (fromEnv ctx) law
  exact ⟨_,applyRow ctx (actualOk hu hf) h.check r.check⟩

end Archive

end Closure

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode