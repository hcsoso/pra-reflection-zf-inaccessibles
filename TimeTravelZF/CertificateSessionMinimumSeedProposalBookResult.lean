import TimeTravelZF.CertificateSessionMinimumSeedProposalApplyIntro
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationValid
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationCancel
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookStatic
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookRule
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

def completeMenu (k : Nat) (p : Program 1) :=
  bothMenu substitution k p (ChoiceCode.atom LibraryCheck.code)

def books (p : Program 1) : Descent.Books (completeMenu k p) := by
  apply Descent.Static.books
  intro n Δ x z a
  exact ChoiceCode.send p (ChoiceCode.right _ (ChoiceCode.right _ (ChoiceCode.right _
    (ChoiceCode.right _ (ChoiceCode.introAtom LibraryCheck.code z a)))))

def price (j : Program 2) := Slot.formulaPeak (off j (.var (n := 31) 0)) + 1

private theorem fitPrice {q : Program 2} (h : price q ≤ d) : Front.fits q d := h

private theorem enoughSpace (a b c d e f g h i j : Nat) :
    ∃ s, a ≤ s ∧ b ≤ s ∧ c ≤ s ∧ d ≤ s ∧ e ≤ s ∧ f ≤ s ∧ g ≤ s ∧ h ≤ s ∧ i ≤ s ∧ j ≤ s := by
  refine ⟨a+b+c+d+e+f+g+h+i+j,?_⟩
  repeat' apply And.intro
  all_goals omega

theorem reduceBody (p : Program 1)
    (ok : Proof hypotheses (TreeSyntax.ok u))
    (child : Proof hypotheses (Opening.good (completeMenu k p) Z OpenCode.context (Evaluation.lower u)))
    (run : Runs (production (Concrete.chosen k)) k (TreeSyntax.guard u)) : Results k := by
  obtain ⟨d,a,b,c,f,g,h,i,j,t,r⟩ := enoughSpace
    (targetSize k) ((RawUse.both substitution witnesses).bound k) Main.required
    (extraWidth (Indexed.complete.entries k)) Structural.required RawNumber.width
    (price (frontGate k true)) (price (frontGate k false)) (price (RawUse.siteKey substitution))
    LibraryCheck.width
  have fit := ScanTable.LaunchCode.enough (Nat.max_le.mp a).1
  have prices : ∀ z, Front.fits (frontGate k z) d := by
    intro z
    cases z
    · exact fitPrice j
    · exact fitPrice i
  exact fromScheme u k (Concrete.width k) substitution p (ChoiceCode.atom LibraryCheck.code) fit a b c (Nat.le_refl _) f g h prices (fitPrice t)
    (LibraryCheck.denies r) ok child run

end WithParts
end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
