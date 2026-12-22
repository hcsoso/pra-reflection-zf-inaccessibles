import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedVisit
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedKeyDeny
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedRulePlan
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedLaunch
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


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open Slot (registerNode)
open HistoryInduction
namespace ChoiceCode
attribute [local irreducible] Arithmetic.Certificate.program
variable {R S : Program 2} {s l j : Term n}


open Joint.Stock (Visit Rows input premises entry)
open TreeSyntax (treeAt)
open Structural (Kind)
variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d) (Ξ : List (Formula 31))
variable {σ : Slots 2 31} {W G Y Z : Term 2}
local notation "T₀" => ForEngine.frame E k d (TreeSyntax.guard u)

variable {E k u fit Ξ}
variable {P Q : Program 2}

open FixedLookup.NumberGate (truthAt)
open Joint.Stock (RawLeaf)
open Joint.Stock.RawLeaf
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric

variable {o : RawLeaf}

open Dynamic.Session.PhysicalLaunch
open MatrixDispatch (GraphOp)
open NumberSite.DynamicSite.Callback.MountedMenu.Raw (Indexed)
open MinimumFold.Pack.Physical.Setup.Restricted.WithStock (extras)
open MinimumFold.Pack.Physical.Setup.Restricted.Extended (extraWidth extraBound)

open Inaccessible.Induction
open Aux.Replay
variable {U : Term 2} {p₀ : Program 1}


def extended (p : Program 1) (P : Program 2) := menu p (join RawNumber.test P)

theorem full (p : Program 1) (room : fitsMenu k d) (cap : Structural.required ≤ d)
    (num : RawNumber.width ≤ d)
    (rest : Denies E k U fit (localStock k fit) L P (Z.subst (Input.small X)))
    (ok : Proof hypotheses (TreeSyntax.ok U))
    (child : Proof hypotheses (Opening.good (extended p P) Z OpenCode.context (Evaluation.lower U))) :
    Joint.Stock.Coverage E k (TreeSyntax.guard U) fit (localStock k fit) L := by
  intro τ w
  exact enters (σ := τ) (w := w) p room cap (combine (RawNumber.denies num (.head _)) rest)
    (RawNumber.supports (fun z h => Opening.admitRule p _ z h)
      (fun h => send p (left _ h))) ok child

theorem numerical (p : Program 1) (room : fitsMenu k d) (cap : Structural.required ≤ d)
    (num : RawNumber.width ≤ d)
    (ok : Proof hypotheses (TreeSyntax.ok U))
    (child : Proof hypotheses (Opening.good (menu p RawNumber.test) Z OpenCode.context (Evaluation.lower U))) :
    Joint.Stock.Coverage E k (TreeSyntax.guard U) fit (localStock k fit) L := by
  intro τ w
  exact enters (σ := τ) (w := w) p room cap (RawNumber.denies num (.head _))
    (RawNumber.supports (fun z h => Opening.admitRule p _ z h) (fun h => send p h)) ok child


end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer


namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open Program PRLogic PRA Scan Assembly Parameter
open Inaccessible Inaccessible.Induction
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.MinimumBody.Opaque (Codes)
open Dynamic.Session.Seed (routeSchema)
open Uniform (hypotheses width)
open Uniform.Fields (SeedArgs)
open Template (HistoryRow)
open Slot.Launch (Symbols)
open Template.Standard (Admissible)
set_option maxHeartbeats 190000
set_option maxRecDepth 7800
set_option pp.maxSteps 160

open Uniform.Fields
open Inaccessible.Induction.Provenance
open Admission.Verify.Issue.Journal.Return.Blueprint
variable (b : Setup) (seed : Term 2 → Term 2)

open Inaccessible.Induction.Transfer (Index.bodies)
open Uniform (law unaryLaw atArity)

open Uniform.Fields.SeedScanner (Engines)
open Pattern (extend)
open ContextCode (Batch)
open ScanTable.LaunchCode (Space)
open ScanTable.LaunchCode.Joint (goalAt frameAt Cases close)
variable (E : Engines) (u : Term 2)

open Uniform.Fields.SeedScanner
open ScanTable.LaunchCode.Joint (Pending checked)
open Dynamic.Session.PhysicalLaunch.NumberSite.DynamicSite.Callback.MountedMenu.Exclude (Facts)

namespace Restricted
open Suffix (full Compiled)
open Dynamic.Session.PhysicalLaunch.ProofPort (Stack)
variable {d : Nat}

open Dynamic.Session.PhysicalLaunch
open PathFold.Packed
open Uniform.Fields.LaunchLog (firstWidth)

open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued
open Slot.Shared.Visible
open Dynamic.Session

open NumberSite NumberSite.DynamicSite NumberSite.DynamicSite.Callback
open NumberSite.DynamicSite.Callback.MountedMenu
variable (s : DynamicSite) (room : Switch.Visible.width ≤ b.width)

open FirstIssues
open Admission.Verify.Ticket (Generates)
open ScanTable.LaunchCode.Joint (OuterChecks checkedRoot)
open Pattern (Slots)
open Exclude (AtBase)

open Inaccessible.Induction.Transfer
namespace WithPrefix
open MountedMenu.Raw (Indexed)
open Extended (extraWidth extraBound)
open ScanTable.LaunchCode.Joint.Stock (Available Coverage assemble path)
open ScanTable.LaunchCode
open ScanTable.LaunchCode.ForEngine.Outer (Distinct)
open ScanTable.LaunchCode.ForEngine.Outer

open ChoiceCode
variable (k m : Nat) {Z : Term 2}
theorem fromTree (p : Program 1) (fit : Space d) (large : targetSize k ≤ d)
    (hb : witnesses.bound k ≤ d) (width : Main.required ≤ d) (site : Concrete.width k ≤ m)
    (extra : fitsMenu k d) (cap : Structural.required ≤ d) (num : RawNumber.width ≤ d)
    (ok : Proof hypotheses (TreeSyntax.ok u))
    (child : Proof hypotheses (Opening.good (menu p RawNumber.test) Z OpenCode.context (Evaluation.lower u)))
    (run : Runs (production (Concrete.site site)) k (TreeSyntax.guard u)) : Results k :=
  conclude u witnesses k m fit large hb width site extra
    (numerical p extra cap num ok child) run

end WithPrefix
end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
