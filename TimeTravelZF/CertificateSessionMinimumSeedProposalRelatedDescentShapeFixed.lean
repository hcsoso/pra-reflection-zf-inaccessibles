import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentShapeOp
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationValid
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenNumber
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}



open Descend (widthAt flag localCtx pos opp deny)
open TreeScan (present)
variable {P : Program 2} {atom binder : Term 3}

open Script.Scan (needLive passLive)
open ArityProgram (formulaArity)
open Descend (arg nextNeg nextConj nextEx)
open Sequence (headEq restEq)

open OpenCode (Part)
open TreeScan (memTransport presentHead presentTail)
open NumberLift (canonical pairCtx renameCtx)
variable {g : Term n}

open Lowering
open Opening (C R good)
open TreeScan (clashCell cutCell unaryCell terminal deniedCtx)
open TreeSyntax (ok)
open Evaluation (raw)
variable {S : Opening.Supports .number P NumberLift.check}

open Inaccessible.Induction Aux Aux.Replay
open TreeScan.Library.Encode (val ident)
open Source.Quote (form num lit)
open TreeScan.Rename (extend)
namespace Shape

open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation
def fixed (A : F) (v : Nat → Term n) (η : Nat → Num → Term n) (d : Nat)
    (h : ∀ j t, Proof Δ (NumberLift.term (η j t))) : Proof Δ (NumberLift.fixed (code v η d A)) := by
  match A with
  | .eq i j => exact Elevate.read0 _ _
  | .mem i j => exact Elevate.read1 _ _
  | .prec i j => exact Elevate.read2 _ _
  | .roof i => exact Elevate.read3 _
  | .bank i => exact Elevate.read4 _
  | .row t i => exact NumberLift.row _ (h _ _)
  | .numEq a b => exact NumberLift.same (h _ _) (h _ _)
  | .lt a b => exact NumberLift.less (h _ _) (h _ _)
  | .neg a => exact NumberLift.neg (fixed a v η d h)
  | .conj a b => exact NumberLift.both (fixed a v η d h) (fixed b v η d h)
  | .ex a => exact NumberLift.obj (fixed a (extend v) η d h)
  | .exN a => exact NumberLift.bind (fixed a v η (d+1) h)
termination_by structural A

def fixedLit (A : F) (v : Nat → Term n) (d : Nat) : Proof Δ (NumberLift.fixed (code v literal d A)) :=
  fixed A v literal d (fun _ t => LiteralSubst.canonicalTerm t)

def zeroSlot (t : Term n) : Proof Δ (.eq (.binary instantiateIndex .zero t) t) :=
  (TreeScan.Inst.indexEq .zero t).eqTrans (zeroBranch _ _)
def succSlot (x t : Term n) : Proof Δ (.eq (.binary instantiateIndex (.unary .succ x) t) x) :=
  (TreeScan.Inst.indexEq (.unary .succ x) t).eqTrans ((succBranch _ _ _).eqTrans (predSucc _))

def firstSlot (t : Term n) := ZF.push t Term.numeral
def firstStep (A : F) (η : Nat → Num → Term n) (d : Nat) (t : Term n) :
    Proof Δ (.eq (TreeScan.Inst.result (code Term.numeral η d A) t) (code (firstSlot t) η d A)) := by
  refine specialize A η d t Term.numeral (firstSlot t) ?_
  intro i
  cases i with
  | zero => exact zeroSlot _
  | succ i => exact succSlot _ _
end Shape
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer