import TimeTravelZF.CertificateSessionMinimumSeedProposalApplyParts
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

open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation renaming Scheme → NumberScheme
open ScanTable.FixedLookup.NumberGate (Part)
def gates (R : NumberScheme) (fit : Space d) := [RawUse.siteKey R,RawBind.siteKey (ScanTable.LaunchCode.scannerAt fit)]
def bothMenu (R : NumberScheme) (k : Nat) (p : Program 1) (P : Program 2) :=
  ChoiceCode.Front.programAt k p (ChoiceCode.join (ChoiceCode.Front.test (RawUse.siteKey R)) P)
theorem fromScheme (R : NumberScheme) (p : Program 1) (P : Program 2) (fit : Space d)
    (large : targetSize k ≤ d)
    (hb : (RawUse.both R witnesses).bound k ≤ d) (width : Main.required ≤ d)
    (site : Concrete.width k ≤ m)
    (extra : fitsMenu k d) (cap : Structural.required ≤ d) (num : RawNumber.width ≤ d)
    (size : ∀ j, Front.fits (frontGate k j) d) (inst : Front.fits (RawUse.siteKey R) d)
    (rest : Denies (production (Concrete.site site)) k u fit (stock witnesses k (gates R fit))
      (language k) P (Z.subst (Input.small X)))
    (ok : Proof hypotheses (TreeSyntax.ok u))
    (child : Proof hypotheses (Opening.good (bothMenu R k p P) Z OpenCode.context (Evaluation.lower u)))
    (run : Runs (production (Concrete.site site)) k (TreeSyntax.guard u)) : Results k := by
  have tickets : Joint.Stock.RawLeaf.Ticket.Ready k d (stock witnesses k (gates R fit)) := by
    intro j a
    have q := stocked extra fit j a
    exact ⟨.tail _ (.tail _ (.tail _ q.1)),q.2⟩
  apply conclude u (RawUse.both R witnesses) k m fit large hb width site extra _ run
  refine ⟨gates R fit,?_,?_⟩
  · intro j mem
    simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨Part.front _ _⟩
    · exact ⟨Part.back _ _⟩
  · intro τ w
    exact Front.covered (σ := τ) (w := w) p tickets cap num
      (.tail _ (.tail _ (.tail _ (.head _)))) size
      (fun j => by cases j; exact .tail _ (.head _); exact .head _)
      (ChoiceCode.combine (Front.denies _ inst (.tail _ (.tail _ (.head _)))) rest) ok child

end WithParts
end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
