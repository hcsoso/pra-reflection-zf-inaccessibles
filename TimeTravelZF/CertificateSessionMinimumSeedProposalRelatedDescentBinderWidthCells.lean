import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinder
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenCells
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
namespace Width
open ObjectWalk.DiagonalRead (accepts widthTest)
open Opening.Specialize (openAt)
variable {c f : Term n}

def keepCtx (a g l : Term n) :
    Proof Δ (.eq (TreeScan.ctx (Evaluation.lower (keepTree a g l))) (C g)) :=
  (lowerContext _).eqTrans ((TreeScan.ctxMap (Opening.cell 1 (AddressCode.pack a) g l)).eqTrans (cellContext _ _ _ _ _))
def forkCtx (a b g l r : Term n) :
    Proof Δ (.eq (TreeScan.ctx (Evaluation.lower (Descend.fork a b g l r))) (C g)) :=
  (lowerContext _).eqTrans ((TreeScan.ctxMap (evaluateCell 2 4 _ g l r)).eqTrans (cellContext _ _ _ _ _))

def witness (a g : Term n) (child : Proof Δ (wide (.unary .succ d) l)) :
    Proof Δ (wide d (AddressCode.witness a g l)) :=
  WidthScan.change ((mapOne lowerCode (Opening.cell 6 (AddressCode.quoted a) g l)).eqTrans
    (TreeScan.lowerWitness _ _ _)).symmEq (.refl _) (WidthScan.witness child)

def witnessN (a g : Term n) (child : Proof Δ (wide d l)) :
    Proof Δ (wide d (AddressCode.witnessN a g l)) :=
  WidthScan.change ((mapOne lowerCode (Opening.cell 8 (AddressCode.quoted a) g l)).eqTrans
    (TreeScan.Library.Encode.lowerWitnessN _ _ _)).symmEq (.refl _) (WidthScan.numberWitness child)

def readPair (j : Nat) (a t g l : Term n) :
    Proof Δ (.eq (Evaluation.raw (openAt j a t g l)) (unaryCell j (pair (R a) (Evaluation.raw t)) (C g)
      (Evaluation.raw l))) :=
  (Opening.cell j _ _ _).eqTrans (mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode
    (mapTwo .nodeCode (.refl _) (ContextRead.app true _ _)) (.refl _))) (.refl _))

def denied (h : Proof Δ (.eq (TreeScan.ctx (Evaluation.lower l)) (C (cons (deny b) g)))) :
    Proof Δ (.eq (TreeScan.ctx (Evaluation.lower l)) (deniedCtx (R b) (C g))) :=
  h.eqTrans ((Opening.push _ _).eqTrans (mapTwo .nodeCode (denyEq b) (.refl _)))
def object (a t b g l : Term n) (lt : Proof Δ (Internal.lower d (.unary .succ t)))
    (fit : Proof Δ (fits d b))
    (ctx : Proof Δ (.eq (TreeScan.ctx (Evaluation.lower l)) (C (cons (deny b) g))))
    (child : Proof Δ (wide d l)) :
    Proof Δ (wide d (openAt 7 a (.unary SourceProgram.literal t) g l)) := by
  let p := pair (R a) (Evaluation.raw (.unary SourceProgram.literal t))
  have e := (pairFields.right (Γ := Δ) (R a) (Evaluation.raw (.unary SourceProgram.literal t))).eqTrans
    (Elevate.readLiteral t)
  exact WidthScan.change ((mapOne lowerCode (readPair 7 a (.unary SourceProgram.literal t) g l)).eqTrans
    (TreeScan.Inst.lowerInstance (denied ctx))).symmEq (.refl _)
    (WidthScan.cut fit (WidthScan.instanceAt (f := p) (replaceBound (.refl _) (mapOne .succ e.symmEq) lt)) child)

def number (a t b g l : Term n) (fit : Proof Δ (fits d b))
    (ctx : Proof Δ (.eq (TreeScan.ctx (Evaluation.lower l)) (C (cons (deny b) g))))
    (child : Proof Δ (wide d l)) :
    Proof Δ (wide d (openAt 9 a (Consistency.num t) g l)) :=
  WidthScan.change ((mapOne lowerCode (readPair 9 a (Consistency.num t) g l)).eqTrans
    (TreeScan.Library.Encode.lowerNum (denied ctx))).symmEq (.refl _)
    (WidthScan.cut fit (WidthScan.terminal (j := 9) _ _ _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide)) child)
end Width
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer