import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenWidth
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenAssemble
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

namespace Opening
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Script.Scan (nonzeroTerm liveEq)
open Transfer Aux Aux.Replay
open SourceProgram (tagged paired literal)
open Translation (lhsLt rhsLt fromLeft fromRight fromTail)
open Indexed (W fetch scan)
open Verify.Grammar (tagOk pairOk literalOk fixedLit fixedNum)
open Verify (gate)
variable {x y a b d : Term n} {p q s : Program 2}

open OpenCode (Part)
open TupleCode (rest stack run)
open Sequence (headEq restEq)
open CodeValidity (saved backEq)
open Evaluation (raw)
open AddressCode (pack packCtx packStep)
open Verify (gate)
set_option maxHeartbeats 350000


open ContextRead (move app)
open Consistency (expand form form9 form10 form11)
open SourceProgram.Checked (taggedAt pairedAt)
open Lowering
attribute [local irreducible] Arithmetic.Certificate.program
variable {g l r : Term n}

open TupleCode (first)
open TreeScan (present presentHead presentTail memTransport)
open ContextRead (input)
variable {P : Program 2} {z : Term n}
variable (part : Part)
variable {Q : Program 3}


namespace Width
open WidthScan (valid)
variable {w : Term n}

def unpack (a b g : Term n) (child : Proof Δ (WidthScan.valid (Evaluation.lower l) w)) :
    Proof Δ (WidthScan.valid (Evaluation.lower (AddressCode.unpack a b g l)) w) := by
  let u := AddressCode.quoted a
  let v := AddressCode.quoted b
  have e := (cell 3 (AddressCode.pair u v) g l (Δ := Δ)).eqTrans
    (mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode
      (mapTwo .nodeCode (.refl _) (ContextRead.app true u v)) (.refl _))) (.refl _))
  exact WidthScan.change ((mapOne lowerCode e).eqTrans (TreeScan.lowerPass 3 (by decide) _ _ _)).symmEq
    (.refl _) (WidthScan.unpack child)

open OpenCode (rowsTerm payloadTerm numbersCtx objectsCtx rowsCtx middle obj)
variable {Γ : List (Formula 2)} {t : Term 2}
def assembled (ok : Proof Γ (TreeSyntax.ok t))
    (child : Proof Γ (WidthScan.valid (Evaluation.lower t) (.binary .add Uniform.width Uniform.width))) :
    Proof Γ (WidthScan.valid (Evaluation.lower (OpenCode.assemble t)) Uniform.width) := by
  have q := TreeSyntax.unpackOk OpenCode.least OpenCode.rest rowsCtx
    (TreeSyntax.unpackOk obj OpenCode.neg middle ok)
  have r := TreeSyntax.resume .row (.var 0) payloadTerm objectsCtx q
  have o := TreeSyntax.resume .object Uniform.width rowsTerm numbersCtx r
  exact resume .number numbers o (resume .object objects r (resume .row groups q
    (unpack _ _ _ (unpack _ _ _ child))))

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite
def runs (k : Nat) (ok : Proof hypotheses (TreeSyntax.ok t))
    (child : Proof hypotheses (WidthScan.valid (Evaluation.lower t) (.binary .add Uniform.width Uniform.width))) :
    MinimumFold.Pack.Physical.Setup.Runs (DynamicSite.Callback.production (DynamicSite.Callback.Concrete.chosen k))
      k (TreeSyntax.guard t) := by
  have eq : Proof hypotheses (.eq (TreeSyntax.guard t) t) := RootCode.yes _ _ ok
  have v := TreeSyntax.guarded (Δ := hypotheses) t
  exact Numerics.Eval.OpeningWidth.runs k _ v
    (assembled v (WidthScan.change (mapOne lowerCode (ContextRead.move eq.symmEq)) (.refl _) child))

end Width
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
