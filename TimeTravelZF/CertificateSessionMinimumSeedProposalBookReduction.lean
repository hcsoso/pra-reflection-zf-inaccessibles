import TimeTravelZF.CertificateSessionMinimumSeedProposalBookDispatch
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenDriver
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



def numerical (p : Program 1) : Descent.NumberRule (completeMenu k p) :=
  fun a => send p (left _ a)

def admitted (p : Program 1) (i j : Index.Idx)
    (read : Index.entry i = variableRead) (give : Index.entry j = variableGive) :
    Descent.Terms.Library (completeMenu k p) where
  books := books k p
  read := fun z => available k p variableRead i read z
  give := fun z => available k p variableGive j give z

def body := Descend.transfer Descent.Shell.program Descent.Bind.program

def certified (p : Program 1) (L : Descent.Terms.Library (completeMenu k p)) (z : Term 2) :
    Proof hypotheses (Descent.proofAt (completeMenu k p) z OpenCode.context body) :=
  Descent.assemble (support k p)
    (Descent.Shell.certified (support k p) (applications k p) L)
    (Descent.Bind.certified (support k p) (applications k p) L.books (numerical k p))
    z (.logical (.premise .zero))

theorem reduceWidth (L : Descent.Terms.Library (completeMenu k (.zero 1)))
    (a : Descent.Width.Atomic Descent.Shell.program) (b : Descent.Width.Binder Descent.Bind.program) :
    Results k := by
  have h := certified k (.zero 1) L .zero
  exact reduceBody body k (.zero 1) h.conjLeft h.conjRight (Descent.Width.runs k a b h.conjLeft)

end WithParts
end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
