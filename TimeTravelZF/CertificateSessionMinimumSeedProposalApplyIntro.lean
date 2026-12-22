import TimeTravelZF.CertificateSessionMinimumSeedProposalApplyResult
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationComplete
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


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch
open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation renaming Scheme → NumericScheme
open Lowering
open Script.Scan
namespace Opening
namespace Use
variable {A t g a b x y z : Term n} {P : Program 2}
def branch (f g : Term n) := TreeScan.clashCell f (deniedCtx f g)
def node (R : NumericScheme) (A t g : Term n) :=
  unaryCell 9 (Travel.pair A t) g (branch (R.form A .zero t) g)

def branchEq (g : Term n) (e : Proof Δ (.eq a b)) : Proof Δ (.eq (branch a g) (branch b g)) :=
  mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode (Elevate.tagMap 0 e)
    (mapTwo .nodeCode (Elevate.tagMap 8 e) (.refl _)))) (.refl _)

def fire (R : NumericScheme) (h : Proof Δ (NumberLift.fixed A))
    (ht : Proof Δ (NumberLift.term t)) (mem : Proof Δ (present g (tagTerm 8 (tagTerm 11 A))))
    (yes : Proof Δ (present g (R.form A .zero t))) :
    Proof Δ (RawUse.accepts R (node R A t g) g) := by
  let x := node R A t g
  let b := R.form A .zero t
  have key : Proof Δ (.eq (TreeScan.argument x) (Travel.pair A t)) := cellArgument _ _ _ _ _ _
  have l := (mapOne .leftCode key).eqTrans (pairFields.left A t)
  have r := (mapOne .rightCode key).eqTrans (pairFields.right A t)
  have e := mapThree R.formulaP l (.refl .zero) r
  have q := mapTwo .pairCode l r
  have p := NumberLift.rewrite l h
  have v := (NumberLift.numMap r).eqTrans (ht.eqTrans r.symmEq)
  refine .conjIntro (.conjIntro p v) (.conjIntro ?_ (.conjIntro
    (Archive.Links.memberBridge (memTransport (.refl _) (Elevate.tagMap 8 (Elevate.tagMap 11 l)) mem))
    (Archive.Links.memberBridge (memTransport (.refl _) e yes))))
  exact (mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode (Elevate.tagMap 9 q)
    (.refl g))) (mapTwo .pairCode (branchEq g e) (.refl .zero))).symmEq

def accepts (R : NumericScheme) (h : Proof Δ (NumberLift.fixed A))
    (ht : Proof Δ (NumberLift.term t)) (mem : Proof Δ (present g (tagTerm 8 (tagTerm 11 A))))
    (yes : Proof Δ (present g (R.form A .zero t))) :
    Proof Δ (.eq (.binary (RawUse.siteKey R) (node R A t g) (TreeScan.ctx (node R A t g))) .one) := by
  have ctx : Proof Δ (.eq (TreeScan.ctx (node R A t g)) g) := cellContext _ _ _ _ _
  exact (mapTwo (RawUse.siteKey R) (.refl _) ctx).eqTrans
    ((RawUse.detect R _ _).give (fire R h ht mem yes))

end Use
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
