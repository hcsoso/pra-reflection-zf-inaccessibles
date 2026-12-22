import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedStop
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
namespace WithPrefix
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

def Supply (b : Setup) (u : Term 2) (s : DynamicSite) (room : Switch.Visible.width ≤ b.width)
    (e : Raw.Prefix) (l : List (Aux.F × Aux.Num)) (f : Program 3) (m : Nat) : Prop :=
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
  Raw.Prefix.Installed u e b room s l f

variable {m : Nat}

theorem initialStock (v : Supply b u s room e l f m) :
    Nonempty (Raw.Prefix.Result e b room s u (language b.k) b.initialSlots firstWidth (origin b)
      (startList b.session) (.var 0)) := by
  obtain ⟨⟨proof⟩,gt,le,cap,menu,gate,tableFit,inc,lt,rows,links⟩ := v
  let a := b.fixedArgs
  exact MountedMenu.Raw.Prefix.start proof gt le cap menu gate tableFit inc lt rows links
    (sourceStart b) a.p a.labels a.base a.aux a.table a.src

theorem returnStock (v : Supply b u s room e l f m) :
    Nonempty (Raw.Prefix.Result e b room s u (language b.k) b.returnSlots LaunchLog.launchWidth (resume b)
      (returnList b.orig b.session) (.var 0)) := by
  obtain ⟨⟨proof⟩,gt,le,cap,menu,gate,tableFit,inc,lt,rows,links⟩ := v
  exact MountedMenu.Raw.Prefix.returning proof gt le cap menu gate tableFit inc lt rows links
    (sourceBack b) (.var 20) (.var 17) baseState.log (requestData b.orig)
    (.var 27) (requestState b.orig) baseState.current

def PathCases (e : Raw.Prefix) (s : DynamicSite) (k : Nat) (u : Term 2) (fit : Space d) :=
  Coverage (production s) k (TreeSyntax.guard u) fit (e.ban fit :: WithStock.extras e.raw k) (language k)

local notation "engine" => production s
local notation "keyU" => TreeSyntax.guard u

theorem fromStock (fit : Space d) (cap : Main.required ≤ d) (more : extraWidth (e.entries b.k) ≤ b.width)
    (ha : e.bound b.k ≤ b.width) (hb : e.bound b.k ≤ d)
    (capacity : Clearance b d) (eq : b.scan = (production s).guardedScan b.k keyU)
    (h : Stack (bank b) σ w G) (target : Stack (frameAt engine b.k d keyU) σ w H)
    (ctx : ∀ xs, Proof hypotheses (.eq (ProofPort.stack (mounted b keyU s room) σ G Δ xs) (H xs)))
    (z : Raw.Prefix.Result e b room s keyU (language b.k) σ w G Δ (.var 0))
    (wide : extraWidth (e.entries b.k) ≤ d) (paths : PathCases e s b.k u fit) :
    Nonempty (Batch (language b.k) w H (fun _ => goalAt engine b.k keyU σ)) := by
  obtain ⟨⟨r⟩,⟨ban⟩⟩ := Raw.Prefix.splitAt e fit h eq ha hb ctx z
  obtain ⟨old⟩ := Root.prior h r.old
  obtain ⟨facts⟩ := Exclude.result fit h target eq capacity.left capacity.right ctx old
  have raw := VaryingMenu.bans b keyU s room e.raw more ctx r
  obtain ⟨param⟩ := Root.result fit h target eq capacity.source capacity.target ctx r.old
    (TowerLift.rises engine b.k keyU fit capacity.tower target)
  have stock : Available (frameAt engine b.k d keyU) σ w H (language b.k)
      (e.ban fit :: WithStock.extras e.raw b.k) := by
    intro A mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨ban⟩
    · exact WithStock.available e.raw engine keyU b.k wide raw A mem
  obtain ⟨p⟩ := path engine b.k keyU fit target facts stock paths
  obtain ⟨a⟩ := Main.main engine b.k u fit cap target (L := language b.k)
  obtain ⟨row⟩ := assemble target rfl facts p a param
  exact ⟨row.cast (fun _ => ForEngine.goal engine b.k keyU fit σ)⟩

theorem both (fit : Space d) (cap : Main.required ≤ d) (more : extraWidth (e.entries b.k) ≤ b.width)
    (ha : e.bound b.k ≤ b.width) (hb : e.bound b.k ≤ d)
    (capacity : Clearance b d)
    (eq : b.scan = (production s).guardedScan b.k keyU)
    (v : Supply b keyU s room e l f m)
    (wide : extraWidth (e.entries b.k) ≤ d) (paths : PathCases e s b.k u fit) :
    Nonempty (Back b engine keyU) ∧ Nonempty (Front b engine keyU) := by
  obtain ⟨first⟩ := initialStock b keyU s room e v
  obtain ⟨last⟩ := returnStock b keyU s room e v
  obtain ⟨a⟩ := fromStock b u s room e fit cap more ha hb capacity eq (sourceStart b) (frontStack b engine keyU d)
    (mountedFirst b engine keyU s room capacity.gt capacity.contexts eq) first wide paths
  obtain ⟨z⟩ := fromStock b u s room e fit cap more ha hb capacity eq (sourceBack b) (backStack b engine keyU d)
    (mountedBack b engine keyU s room capacity.gt capacity.contexts eq) last wide paths
  exact ⟨Suffix.compile (f := b.returnCtx engine keyU) (g := fun _ => goalAt engine b.k keyU b.returnSlots) z,
    Suffix.compile (f := b.initialCtx engine keyU) (g := fun _ => goalAt engine b.k keyU b.initialSlots) a⟩

variable (k m : Nat)
def size (e : Raw.Prefix) (k : Nat) :=
  max (physicalSize k) (max (extraWidth (e.entries k))
    (max (e.bound k) (Raw.Prefix.capacityFor e k Index.sites (.zero 3))))

def initial (e : Raw.Prefix) (k : Nat) (C : Codes) (s : DynamicSite) (x : Term 2) : Setup :=
  { blank k C s x with reserve := size e k }

theorem launchBoth (fit : Space d) (large : targetSize b.k ≤ d)
    (hb : e.bound b.k ≤ d)
    (space : size e b.k ≤ b.reserve) (orig : b.orig = .zero)
    (eq : b.scan = (production s).guardedScan b.k keyU)
    (cert : Certifies s b.k m (language b.k)) (gt : 3 < m) (le : (Callback.budget b.k).width ≤ m)
    (gate : Generates b.C.gate) (links : Raw.Prefix.Installed keyU e b room s Index.sites (.zero 3))
    (width : Main.required ≤ d) (more : extraWidth (e.entries b.k) ≤ d) (paths : PathCases e s b.k u fit) :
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
  exact both b u s room e fit width (Nat.max_le.mp hx).1 (Nat.max_le.mp (Nat.max_le.mp hx).2).1 hb bounds eq supply more paths

theorem conclude (fit : Space d) (large : targetSize k ≤ d)
    (hb : e.bound k ≤ d) (width : Main.required ≤ d) (site : Concrete.width k ≤ m)
    (roomExtra : extraWidth (e.entries k) ≤ d) (paths : PathCases e (Concrete.site site) k u fit)
    (run : Runs (production (Concrete.site site)) k keyU) : Results k := by
  let S := Concrete.site site
  obtain ⟨c,ok,reduce⟩ := reduceToTable k
  let B := initial e k c S keyU
  have gate : Generates c.gate := (ok B.session rfl (.zero 1)).gate
  have h : size e k ≤ B.width := B.reserved
  obtain ⟨base,more⟩ := Nat.max_le.mp h
  have side := (Nat.max_le.mp (Nat.max_le.mp base).2).1
  have capacity := (Nat.max_le.mp (Nat.max_le.mp more).2).2
  let D := Raw.Prefix.install keyU e B side S Index.sites (.zero 3)
  have links := Raw.Prefix.installed keyU e B side S Index.sites (.zero 3) capacity
  obtain ⟨⟨r⟩,⟨a⟩⟩ := launchBoth D u S _ e m fit large hb (Nat.le_refl _) rfl rfl
    (Concrete.proof site) (Concrete.wide site) (Concrete.fits site) gate links width roomExtra paths
  have sz : launchWidth k ≤ D.reserve := Nat.le_trans
    (Nat.le_max_left _ _ : launchWidth k ≤ physicalSize k) (Nat.le_max_left _ _ : physicalSize k ≤ size e k)
  exact reduce (D.afterCode r.code) a.code rfl rfl sz r.expr a.expr
    (scanned D (production S) keyU sz rfl rfl run r a)

end WithPrefix
end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
