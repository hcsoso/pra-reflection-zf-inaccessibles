import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterStructuralBuild
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainBatch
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

namespace Structural
open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session
open Dynamic.Session.Prune (branch)
open FixedBook (full)
open Slot (registerNode registerContext)
open Inaccessible.Induction.Transfer.Index (legacy)
open Script.Scan (nonzeroTerm)
open TreeScan (ctx argument)
variable {x y z l r a b u g : Term n} {S : Slot 2}
attribute [local irreducible] Arithmetic.Certificate.program
attribute [local irreducible] TreeScan.scan
set_option maxHeartbeats 250000

open Script.Scan (liveEq)
open Lowering
open TreeScan (present push)
namespace Build
variable {i j : Nat}

open TreeScan.Inst Script.Scan ZF.Bisimulation
def inst (i : Term n) (mem : Proof Δ (present g (TreeScan.Inst.denied a)))
    (yes : Proof Δ (present g (TreeScan.Inst.result a i))) :
    Proof Δ (condition .inst (unaryCell 7 (keyTerm a i) g
      (clashCell (TreeScan.Inst.result a i) (deniedCtx (TreeScan.Inst.result a i) g)))) := by
  let b := TreeScan.Inst.result a i
  let l := clashCell b (deniedCtx b g)
  let x := unaryCell 7 (keyTerm a i) g l
  have eg : Proof Δ (.eq (TreeScan.ctx x) g) := cellContext _ _ _ _ _
  have el : Proof Δ (.eq (TreeScan.lhs x) l) := cellLeft _ _ _ _ _
  have ec : Proof Δ (.eq (TreeScan.ctx l) (deniedCtx b g)) := cellContext _ _ _ _ _
  have hit := memTransport (.refl g) (suppliedEq ec) yes
  have ok : Proof Δ (Kind.inst.accepts x) := gateIntro
    (supplyEq (y := .one) (z := .zero) eg el) (oneEq _) hit
    ((unaryTest 7 TreeScan.Inst.principal TreeScan.Inst.child x (keyTerm a i) g l .one .zero
      _ _ (cellArgument _ _ _ _ _ _) eg el (TreeScan.Inst.principalEq _ _ _) (TreeScan.Inst.childEq _ _ _)).intro
      (.conjIntro (.refl _) (.conjIntro mem (.conjIntro ec (.refl _)))))
  have k : Proof Δ (Kind.clash.accepts l) := clashCellOk (presentTail _ yes) (presentHead _ _)
  exact .conjIntro ok (.conjIntro (liveEq el.symmEq (positive _ _ _ _ _))
    (.conjIntro (.refl _) ((mapThree clashRule el (.refl _) (.refl _)).eqTrans k)))
end Build
end Structural
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer