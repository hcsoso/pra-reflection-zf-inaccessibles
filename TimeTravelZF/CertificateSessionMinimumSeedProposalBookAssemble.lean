import TimeTravelZF.CertificateSessionMinimumSeedProposalBookResolve
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentAssemble
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsVariable
set_option autoImplicit false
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
namespace WithParts
open ScanTable.FixedLookup.NumberGate (off)
open MountedMenu.Raw (Indexed)
open Extended (extraWidth extraBound)
open ScanTable.LaunchCode.Joint.Stock (Available Coverage assemble path)
open ScanTable.LaunchCode
open ScanTable.LaunchCode.ForEngine.Outer (Distinct)
open ScanTable.LaunchCode.ForEngine.Outer
variable (e : Raw.Prefix)
attribute [local irreducible] Arithmetic.Certificate.program

variable {σ : Slots 2 31} {w : Term 2} {G H : Term 2 → Term 2} {Δ : List (Formula 31)}
variable {l : List (Aux.F × Aux.Num)} {f : Program 3}

variable {m : Nat}

open ChoiceCode
open NumberSite.DynamicSite.Callback.MountedMenu.Root (frontGate)
open ContextCode.Loop (X)
variable (k m : Nat) {Z : Term 2}

open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation renaming concrete → substitution
open ScanTable.FixedLookup.NumberGate (Part)


def support (p : Program 1) : Opening.Supports .number (completeMenu k p) NumberLift.check :=
  RawNumber.supports (fun z a => Opening.admitRule p _ z a) (fun a => send p (left _ a))

def applications (p : Program 1) : Opening.Specialize.Support (completeMenu k p) substitution where
  rule := fun z h => (support k p).rule z h
  use := fun z h => send p (right _ (right _ (right _ (left _ (Front.give _ z h)))))

def available (p : Program 1) (B : Book) (i : Index.Idx) (e : Index.entry i = B)
    {n : Nat} {Δ : List (Formula n)} (z : Term n) :
    Proof Δ (Descent.proofAt (completeMenu k p) z
      (Scan.cons (.numeral (Aux.Replay.Numeric.formulaCode B.bad)) .zero) (Descent.addr B)) := by
  subst B
  exact books k p z i

theorem reduceTransfer (p : Program 1) (atom binder : Term 3)
    (a : Descent.Atomic (completeMenu k p) atom)
    (b : Descent.Binder (completeMenu k p) binder)
    (run : Runs (production (Concrete.chosen k)) k (TreeSyntax.guard (Descend.transfer atom binder))) :
    Results k := by
  have adm : Proof hypotheses (Uniform.admissible (.var 0) (.var 1)) := .logical (.premise .zero)
  have h := Descent.assemble (support k p) a b .zero adm
  exact reduceBody _ k p h.conjLeft h.conjRight run

end WithParts
end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
