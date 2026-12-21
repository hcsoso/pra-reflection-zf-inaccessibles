import TimeTravelZF.CertificateArchiveStamp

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

def header (u f x c : Term n) :=
  Pattern.form (inputs u f x c) (stamp (.var 0) (.var 1) (.var 2) (.var 3))
def deep (c : Term n) :=
  Pattern.form (Path.ArithmeticRead.direct (Fin.cases c Fin.elim0)) (Deep.ok (.var (n := 1) 0))

structure Certified (Δ : List (Formula n)) (w g u f x c : Term n) where
  owner : Proof Δ (expression w u)
  formula : Proof Δ (expression w f)
  payload : Proof Δ (expression w x)
  tree : Proof Δ (expression w c)
  shape : Row Δ w g (header u f x c)
  verified : Row Δ w g (deep c)

def Certified.save (r : Certified Δ w g u f x c) (ctx : Proof Δ (envOk w g)) :
    Row Δ w g (saved u f x c) := by
  have v := directValid (fourOk r.owner r.formula r.payload r.tree)
  have left := Pattern.formProof v.valid (stamp (.var 0) (.var 1) (.var 2) (.var 3))
  have right := Pattern.formProof v.valid (Deep.ok (.var 3))
  exact ⟨_,pairRow ctx left right r.shape.check r.verified.check⟩

def Certified.evidence (r : Certified Δ w g u f x c) (ctx : Proof Δ (envOk w g))
    (e : Row Δ w g (linked u f z (value a))) : Evidence Δ w g u f z a :=
  ⟨r.owner,r.formula,e,useSaved ctx r.owner r.formula r.payload r.tree (r.save ctx)⟩

def rejectEquality (d : Challenge Δ w g z y i (same a b))
    (r : Certified Δ w g u f x c) (e : Row Δ w g (linked u f z (value (same a b)))) :
    Template.HistoryRow L Δ w g bottom :=
  refuteSame d (r.evidence d.ctx e)

def rejectInequality (d : Challenge Δ w g z y i (smaller a b))
    (r : Certified Δ w g u f x c) (e : Row Δ w g (linked u f z (value (smaller a b)))) :
    Template.HistoryRow L Δ w g bottom :=
  refuteSmaller d (r.evidence d.ctx e)

end Archive

end Closure

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode