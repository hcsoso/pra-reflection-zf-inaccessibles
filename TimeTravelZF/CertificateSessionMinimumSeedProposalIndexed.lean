import TimeTravelZF.CertificateSessionMinimumSeedProposalExtraLaunch
import TimeTravelZF.CertificateSessionMinimumContextTableMenuRawIndexedService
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
namespace VaryingMenu
open MountedMenu.Raw (Indexed)
open ScanTable.LaunchCode.ForEngine.Outer (Distinct)
open ScanTable.LaunchCode.ForEngine.Outer
variable (e : Indexed)
attribute [local irreducible] Arithmetic.Certificate.program

open Extended (extraWidth extraBound)

def Bans (e : Indexed) (k : Nat) (σ : Slots 2 31) (w : Term 2) (H : Term 2 → Term 2) :=
  ∀ j ∈ e.entries k, Nonempty (Batch (language k) w H
    (fun _ => Pattern.form σ (j.active (.var 0)).neg))
def Supply (b : Setup) (u : Term 2) (s : DynamicSite) (room : Switch.Visible.width ≤ b.width)
    (e : Indexed) (l : List (Aux.F × Aux.Num)) (f : Program 3) (m : Nat) : Prop :=
  Nonempty (Certifies s b.k m (language b.k)) ∧
  3 < m ∧
  (Callback.budget b.k).width ≤ m ∧
  (physicalCapacity b.k).width ≤ b.width ∧
  menuCapacity.width ≤ b.width ∧
  Generates b.C.gate ∧
  Sheet.tableWidth b.k l ≤ b.width ∧
  Inaccessible.Induction.Transfer.Index.sites ⊆ l ∧
  Slot.formulaPeak Procedure.fieldSchema < b.width ∧
  (loadCapacity b.k).width ≤ b.width ∧
  Raw.Indexed.Installed u e b room s l f

variable {l : List (Aux.F × Aux.Num)} {f : Program 3} {m : Nat}

theorem initialStock (v : Supply b u s room e l f m) :
    Nonempty (Raw.Indexed.Result e b room s u (language b.k) b.initialSlots firstWidth (origin b)
      (startList b.session) (.var 0)) := by
  obtain ⟨⟨proof⟩,gt,le,cap,menu,gate,tableFit,inc,lt,rows,links⟩ := v
  let a := b.fixedArgs
  exact MountedMenu.Raw.Indexed.start proof gt le cap menu gate tableFit inc lt rows links
    (sourceStart b) a.p a.labels a.base a.aux a.table a.src

theorem returnStock (v : Supply b u s room e l f m) :
    Nonempty (Raw.Indexed.Result e b room s u (language b.k) b.returnSlots LaunchLog.launchWidth (resume b)
      (returnList b.orig b.session) (.var 0)) := by
  obtain ⟨⟨proof⟩,gt,le,cap,menu,gate,tableFit,inc,lt,rows,links⟩ := v
  exact MountedMenu.Raw.Indexed.returning proof gt le cap menu gate tableFit inc lt rows links
    (sourceBack b) (.var 20) (.var 17) baseState.log (requestData b.orig)
    (.var 27) (requestState b.orig) baseState.current


variable {σ : Slots 2 31} {w : Term 2} {G H : Term 2 → Term 2} {Δ : List (Formula 31)}
theorem bans (cap : extraWidth (e.entries b.k) ≤ b.width)
    (ctx : ∀ xs, Proof hypotheses (.eq (ProofPort.stack (mounted b u s room) σ G Δ xs) (H xs)))
    (x : Raw.Indexed.Result e b room s u (language b.k) σ w G Δ (.var 0)) :
    Bans e b.k σ w H := by
  intro j mem
  obtain ⟨p⟩ := x.extra j mem
  have small := extraBound cap j mem
  refine ⟨(p.context ctx).cast (fun xs => ?_)⟩
  let t := mounted b u s room xs
  have ht : Slot.formulaPeak (j.active (.var (n := 31) 0)).neg < t.arity := by
    rw [show t.arity = b.width from mountedArity b u s room xs]
    exact small
  exact (t.staticForm σ _ ht).symmEq

end VaryingMenu
end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
