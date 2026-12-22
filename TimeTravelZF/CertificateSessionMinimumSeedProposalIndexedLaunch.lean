import TimeTravelZF.CertificateSessionMinimumSeedProposalIndexedCases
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
open Extended (extraWidth)
open ScanTable.LaunchCode.ForEngine.Outer (Distinct)
open ScanTable.LaunchCode.ForEngine.Outer
variable (e : Indexed)
attribute [local irreducible] Arithmetic.Certificate.program


variable {σ : Slots 2 31} {w : Term 2} {G H : Term 2 → Term 2} {Δ : List (Formula 31)}
variable {l : List (Aux.F × Aux.Num)} {f : Program 3}


variable (k m : Nat)
local notation "keyU" => TreeSyntax.guard u
def size (e : Indexed) (k : Nat) :=
  max (physicalSize k) (max (extraWidth (e.entries k)) (Raw.Indexed.capacityFor e k Index.sites (.zero 3)))

def initial (e : Indexed) (k : Nat) (C : Codes) (s : DynamicSite) (x : Term 2) : Setup :=
  { blank k C s x with reserve := size e k }

theorem launchBoth (fit : Space d) (large : targetSize b.k ≤ d)
    (space : size e b.k ≤ b.reserve) (orig : b.orig = .zero)
    (eq : b.scan = (production s).guardedScan b.k keyU)
    (cert : Certifies s b.k m (language b.k)) (gt : 3 < m) (le : (Callback.budget b.k).width ≤ m)
    (gate : Generates b.C.gate) (links : Raw.Indexed.Installed keyU e b room s Index.sites (.zero 3))
    (width : Main.required ≤ d) (paths : PathCases e s b.k u fit) :
    Nonempty (Back b (production s) keyU) ∧ Nonempty (Front b (production s) keyU) := by
  have h := Nat.le_trans space b.reserved
  obtain ⟨h,hx⟩ := Nat.max_le.mp h
  simp only [physicalSize,Nat.max_le] at h
  obtain ⟨_,_,_,⟨wide,ctx⟩,⟨source,left⟩,⟨cap,menu⟩,tableFit,lt,rows⟩ := h
  simp only [targetSize,Nat.max_le] at large
  obtain ⟨_,target,right,tower⟩ := large
  have bounds : Clearance b d := ⟨wide,by rw [orig]; exact ctx,source,target,left,right,tower⟩
  have supply : Supply b keyU s room e Index.sites (.zero 3) m :=
    ⟨⟨cert⟩,gt,le,cap,menu,gate,tableFit,fun _ a => a,lt,rows,links⟩
  exact both b u s room e fit width (Nat.max_le.mp hx).1 bounds eq supply paths

theorem conclude (fit : Space d) (large : targetSize k ≤ d)
    (width : Main.required ≤ d) (site : Concrete.width k ≤ m)
    (paths : PathCases e (Concrete.site site) k u fit)
    (run : Runs (production (Concrete.site site)) k keyU) : Results k := by
  let S := Concrete.site site
  obtain ⟨c,ok,reduce⟩ := reduceToTable k
  let B := initial e k c S keyU
  have gate : Generates c.gate := (ok B.session rfl (.zero 1)).gate
  have h : size e k ≤ B.width := B.reserved
  obtain ⟨base,more⟩ := Nat.max_le.mp h
  have side := (Nat.max_le.mp (Nat.max_le.mp base).2).1
  have capacity := (Nat.max_le.mp more).2
  let D := Raw.Indexed.install keyU e B side S Index.sites (.zero 3)
  have links := Raw.Indexed.installed keyU e B side S Index.sites (.zero 3) capacity
  obtain ⟨⟨r⟩,⟨a⟩⟩ := launchBoth D u S _ e m fit large (Nat.le_refl _) rfl rfl
    (Concrete.proof site) (Concrete.wide site) (Concrete.fits site) gate links width paths
  have sz : launchWidth k ≤ D.reserve := Nat.le_trans
    (Nat.le_max_left _ _ : launchWidth k ≤ physicalSize k) (Nat.le_max_left _ _ : physicalSize k ≤ size e k)
  exact reduce (D.afterCode r.code) a.code rfl rfl sz r.expr a.expr
    (scanned D (production S) keyU sz rfl rfl run r a)

end VaryingMenu
end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
