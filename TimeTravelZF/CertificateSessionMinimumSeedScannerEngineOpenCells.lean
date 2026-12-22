import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenDriver
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentAssemble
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

open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Transfer Aux Aux.Replay
open Verify.Grammar (fixedLit)
open AddressCode (pack quoted)
open TreeSyntax (binary quote labelOk packOk cellOk)


namespace Width
open ObjectWalk.DiagonalRead (accepts widthTest)

def fits (d a : Term n) := accepts d (R a)
def wide (d l : Term n) := WidthScan.valid (Evaluation.lower l) d

def cut (fit : Proof Δ (fits d a)) (u : Proof Δ (wide d l)) (v : Proof Δ (wide d r)) (g : Term n) :
    Proof Δ (wide d (cutTree a g l r)) :=
  WidthScan.change ((mapOne lowerCode (evaluateCell 3 2 (AddressCode.quoted a) g l r)).eqTrans
    (lowerCut _ _ _ _)).symmEq (.refl _) (WidthScan.cut fit u v)

def clash (a g d : Term n) : Proof Δ (wide d (clashTree a g)) := by
  have e := (evaluateCell (Δ := Δ) 0 0 (AddressCode.quoted a) g AddressCode.nil AddressCode.nil).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode Verify.base Verify.base))
  exact WidthScan.change ((mapOne lowerCode e).eqTrans (lowerLeaf _ _)).symmEq (.refl _)
    (WidthScan.terminal (j := 0) _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))

def keep (a g : Term n) (h : Proof Δ (wide d l)) : Proof Δ (wide d (keepTree a g l)) :=
  WidthScan.change ((mapOne lowerCode (Opening.cell 1 (pack a) g l)).eqTrans
    (lowerPass 1 (by decide) _ _ _)).symmEq (.refl _) (WidthScan.keep h)

def formula (fixed : Proof Δ (NumberLift.fixed a)) (scope : Proof Δ (ObjectRoom.valid d a)) :
    Proof Δ (fits d a) :=
  change fixed (ObjectRoom.Checked.atWidth scope)


end Width
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
