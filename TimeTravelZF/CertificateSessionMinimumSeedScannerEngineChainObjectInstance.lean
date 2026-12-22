import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectCells
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenBinder
import TimeTravelZF.CertificateInstanceRaise
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue extendBound slotBound scopedBy replaceBound)
open ArityProgram (termArity atomArity formulaArity)
open Bounds (inForm inTerm fitsWidth)
open Inaccessible.Induction
open TreeScan.Travel (pair fst snd)
variable {n : Nat} {Δ : List (Formula n)} {m w d v x y a b p q z : Term n}
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
set_option pp.maxSteps 100

open Bounds (combine val field leftField rightField rowStep branch oneChild twoChildren combined fstAt sndAt)

namespace Instantiate
open Arity.Rename (rn)
open Walk (Mode)
variable {k h u i j : Term n} {f : Program 2}

open TreeScan
open Parameter.ScanTable.LaunchCode.ForEngine.Outer.Elevate (room enough small tagMap joinMap)
open Rename.Target (entry)
variable {c r t l g : Term n}

open Template (Row)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SourceProgram.Checked.AllowanceRead (target)
open SeedDenotation (tag)
open RootCut (four)
open ClaimCode.Path.ArithmeticRead.Traverse (five)
open Links (via liftTwo)
open TreeScan.Travel.Inputs
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
attribute [local irreducible] Arithmetic.Certificate.program
set_option maxHeartbeats 450000
variable {o e : Term n}

open NumericOnly (tagEq)
open Arity.TwoLevels (seven)
open ObjectRoom.Instantiate

open Arity.Instance (tr)
open Arity.TwoLevels (Cell guard accepts)
open SeedDescent.DepthFold (Check)
open Arity.Script (item)
variable {r₀ : Term n}
namespace Plan

def data (w g m k : Term n) := pair w (pair g (pair m k))
def first (w g m k : Term n) : Proof Δ (.eq (fst (data w g m k)) w) := pairFields.left _ _
def second (w g m k : Term n) : Proof Δ (.eq (ctx (data w g m k)) g) :=
  (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
def rest (w g m k : Term n) : Proof Δ (.eq (snd (snd (data w g m k))) (pair m k)) :=
  (mapOne .rightCode (pairFields.right _ _)).eqTrans (pairFields.right _ _)
def third (w g m k : Term n) : Proof Δ (.eq (fuel (data w g m k)) m) :=
  (mapOne .leftCode (rest _ _ _ _)).eqTrans (pairFields.left _ _)
def fourth (w g m k : Term n) : Proof Δ (.eq (idx (data w g m k)) k) :=
  (mapOne .rightCode (rest _ _ _ _)).eqTrans (pairFields.right _ _)

def start (E : Env Δ (.unary .succ w) g m) (k : Term n) :
    Proof Δ (ready (data w g m k)) :=
  .conjIntro ((mapTwo Context.valid (second _ _ _ _) (mapOne .succ (first _ _ _ _))).eqTrans E.ctx)
    ((mapTwo Expression.valid (third _ _ _ _) (mapOne .succ (first _ _ _ _))).eqTrans E.ok)

def run (E : Env Δ (.unary .succ w) g m) (k o : Term n)
    (ok : Proof Δ (Arity.valid (Descent.room w d) x)) : Row Δ (.unary .succ w) g (goal m k d o x) := by
  let z := data w g m k
  have eq := first (Δ := Δ) w g m k
  have h := script.prove o (m := z) (d := d) (Arity.widen (mapTwo .add eq.symmEq (.refl _)) ok)
  let p := pass h (start E k)
  exact ⟨_,p.check.eqTrans (mapTwo .nodeCode (mapOne .succ eq) (mapTwo .nodeCode (second _ _ _ _)
    (move (third _ _ _ _) (fourth _ _ _ _) (.refl _) (.refl _))))⟩

def instantiated (h : Proof Δ (envOk (.unary .succ w) g)) (k : Term n) (ok : Proof Δ (Arity.valid w x)) :
    Row Δ (.unary .succ w) g (equals
      (output (ChainCode.translate .zero (rn x .one (.unary .succ k)) .zero) (target k))
      (ChainCode.translate .zero (rn x .zero k) .zero)) := by
  let v := Arity.widen (addZero w).symmEq ok
  let E : Env Δ (.unary .succ w) g (left k .zero .zero x) := ⟨h,leftOk _ _ v⟩
  let p := finishRow E (rightOk _ _ v) (run E k .zero v)
  have e := (Walk.raisedZero (Δ := Δ) (left k .zero .zero x)).symmEq
  have f := (Walk.raisedZero (Δ := Δ) (right k .zero .zero x)).symmEq
  exact p.cast (Template.pairMove 1 (Carry.exprMove
    (v := slots (left k .zero .zero x) (target k))
    (z := slots (ChainCode.translate .zero (rn x .one (.unary .succ k)) .zero) (target k))
    (Fin.cases e (Fin.cases (.refl _) (fun j => Fin.elim0 j))) (Inst.result (.var 0) (.var 1))) f)


def outMove (i : Term n) (eq : Proof Δ (.eq a b)) : Proof Δ (.eq (output a i) (output b i)) :=
  Carry.exprMove (v := slots a i) (z := slots b i)
    (Fin.cases eq (Fin.cases (.refl _) (fun j => Fin.elim0 j))) (Inst.result (.var 0) (.var 1))

def advanced (h : Proof Δ (envOk (.unary .succ w) g)) (ok : Proof Δ (Arity.valid w x))
    (e : Proof Δ (.eq i (.unary .succ k))) :
    Row Δ (.unary .succ w) g (equals
      (output (ChainCode.translate .zero (rn x .one i) .zero) (target k))
      (ChainCode.translate .zero (rn x .zero k) .zero)) :=
  (instantiated h k ok).cast (Template.pairMove 1
    (outMove _ (Numerics.Eval.Contexts.translateEq (mapThree RenameCode.rename (.refl _) (.refl _) e.symmEq)))
    (.refl _))

def atState (h : Proof Δ (envOk (.unary .succ w) g)) (ok : Proof Δ (Arity.valid w (TupleCode.first (TupleCode.rest x))))
    (e : Proof Δ (.eq (TupleCode.first x) (.unary .succ (ObjectCode.dec x)))) :
    Row Δ (.unary .succ w) g (equals (output (ObjectCode.lhs x) (ObjectCode.slot x)) (ObjectCode.rhs x)) :=
  advanced h (Chains.objValid ok) e
end Plan

end Instantiate
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
