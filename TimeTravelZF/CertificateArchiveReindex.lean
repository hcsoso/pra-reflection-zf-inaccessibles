import TimeTravelZF.CertificateArchiveReader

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

open Path.ArithmeticRead.Logic.Machine (truthMove)
open ArityProgram (formulaArity)

def reindex (d : Challenge Δ w g z y i a) (e : Proof Δ (.eq a b)) :
    Challenge Δ w g z y i b where
  ctx := d.ctx
  frame := d.frame
  tuple := d.tuple
  scope := Bounds.transport (mapOne formulaArity e) d.scope
  matching := d.matching
  denied := d.denied.cast (pairMove 3 (truthMove e (.refl _)) (.refl _))

def valueMove (e : Proof Δ (.eq a b)) : Proof Δ (.eq (value a) (value b)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (mapOne SourceProgram.generator e) (.refl _)))

theorem linkedAt (u f z x : Term n) :
    linked u f z x = equals
      (TupleSyntax.bin (program (Partial.Walk.run true)) f (Matching.numbers u))
      (TupleSyntax.bin (program (Partial.Walk.run true)) x (Matching.numbers z)) := by
  rfl

def reindexLink (h : Row Δ w g (linked u f z (value a))) (e : Proof Δ (.eq a b)) :
    Row Δ w g (linked u f z (value b)) := by
  rw [linkedAt] at h ⊢
  exact h.cast (pairMove 1 (.refl _) (binMove _ (valueMove e) (.refl _)))

end Archive

end Closure

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode