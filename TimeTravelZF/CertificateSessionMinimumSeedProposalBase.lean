import TimeTravelZF.CertificateSessionMinimumSeedProposalMount
import TimeTravelZF.CertificateSessionMinimumContextTableMenuRootFinish
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open TreeScan
open Slot (compiled peak)
open ScannerCode (fixedP)
variable {n : Nat} {Δ : List (Formula n)} {S : Slot n}
variable {x y z : Term n} {p q r : Program 3}
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
set_option pp.maxSteps 180

open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open FixedLookup.NumberGate (truthAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.Prune (peel)
open FixedBook (full)
open Slot (registerNode registerContext)


open Dynamic.Session.PhysicalLaunch
open ProofPort (Stack statement stack)
open NumberSite.DynamicSite.Callback.MountedMenu (useBatch)
open MinimumFold.Pack (Expressible Frame)
open MinimumFold.Pack.ContextCode (Batch)
open Pattern (Slots)
open Uniform (hypotheses)
open Uniform.Fields.SeedScanner (Engines)
variable {F : Term 2 → Slot 2} {G : Term 2 → Term 2} {w : Term 2} {σ : Slots 2 31}
variable {L : HistoryInduction.Language} {d : Nat}


namespace Joint
open NumberSite.DynamicSite.Callback
open MountedMenu.Exclude (Facts AtBase)
variable {fit : Space d}

open MountedMenu.Root (scopedLayer)
structure OuterChecks (F : Term 2 → Slot 2) (σ : Slots 2 31) (w : Term 2) (G : Term 2 → Term 2)
    (L : HistoryInduction.Language) (fit : Space d) where
  paths : InScope F σ w G L fit (outerMiss (inner (leaf d) (choices fit)) (outer fit) (.var 0))
  main : InScope F σ w G L fit (onLayer (leaf d) (choices fit) (leaf d) (.var 0)).neg

theorem finishRoot (h : Stack F σ w G) (arity : (F .zero).arity = d)
    (c : Facts F σ w G L fit) (p : OuterChecks F σ w G L fit)
    (base : AtBase F σ w G L (scopedLayer fit (.var 0))) :
    Nonempty (AtBase F σ w G L (Slot.launchLaw (scannerAt fit) (.var 0) .falsum)) := by
  have space : ∀ T : Slot 2, T.arity = (F .zero).arity → Slot.VariableRoom 29 T :=
    fun T eq => (Slot.variableCapacity 29).fits T
      (by rw [eq,arity]; exact (Nat.max_le.mp fit.fits).2)
  obtain ⟨r⟩ := h.compile (L := L) (Δ := scope fit)
    (A := eliminate (leaf d) (choices fit) (outer fit) (.var 0))
    (fun T e => scopeRule (space T e) _ _ _ _)
  let q := scannerAt fit
  let x := Term.var (n := 31) 0
  obtain ⟨law⟩ := h.compile (L := L) (Δ := []) (fun T _ => compose (t := T) q x
    (Slot.noSucc q x) (numbers q x) (leavesAt x)
    (outerMiss (inner (leaf d) (choices fit)) (outer fit) x)
    (onLayer (leaf d) (choices fit) (leaf d) x).neg
    (onLayer (leaf d) (choices fit) (choices fit) x).neg)
  let beginRow := mp h (mp h law (exportRow (fit := fit) r)) c.successor
  let fixed := mp h (mp h beginRow c.numbers) c.leaves
  let partialRow := mp h (mp h fixed (exportRow p.paths)) (exportRow p.main)
  exact ⟨mp h partialRow base⟩

theorem checkedRoot (E : Engines) (k : Nat) (u : Term 2)
    (v : Template.Standard.Admissible hypotheses σ w)
    (e : Expressible G) (ctx : ∀ xs, Proof hypotheses (envOk w (G xs)))
    (c : Facts (frameAt E k d u) σ w G L fit)
    (p : OuterChecks (frameAt E k d u) σ w G L fit)
    (base : AtBase (frameAt E k d u) σ w G L (scopedLayer fit (.var 0))) :
    Nonempty (Batch L w G (fun _ => goalAt E k u σ)) := by
  obtain ⟨row⟩ := finishRoot (port E k d u v e ctx) rfl c p base
  exact ⟨row.cast (fun _ => ForEngine.goal E k u fit σ)⟩

end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode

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

set_option maxHeartbeats 450000
def Supply (b : Setup) (u : Term 2) (s : DynamicSite) (room : Switch.Visible.width ≤ b.width)
    (l : List (Aux.F × Aux.Num)) (f : Program 3) (m : Nat) : Prop :=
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
  Root.Installed u b room s l f

variable {l : List (Aux.F × Aux.Num)} {f : Program 3} {m : Nat}

theorem initialStock (v : Supply b u s room l f m) :
    Nonempty (Root.Result b room s u (language b.k) b.initialSlots firstWidth (origin b)
      (startList b.session) (.var 0)) := by
  obtain ⟨⟨proof⟩,gt,le,cap,menu,gate,tableFit,inc,lt,rows,links⟩ := v
  let a := b.fixedArgs
  exact MountedMenu.Root.start proof gt le cap menu gate tableFit inc lt rows links
    (sourceStart b) a.p a.labels a.base a.aux a.table a.src

theorem returnStock (v : Supply b u s room l f m) :
    Nonempty (Root.Result b room s u (language b.k) b.returnSlots LaunchLog.launchWidth (resume b)
      (returnList b.orig b.session) (.var 0)) := by
  obtain ⟨⟨proof⟩,gt,le,cap,menu,gate,tableFit,inc,lt,rows,links⟩ := v
  exact MountedMenu.Root.returning proof gt le cap menu gate tableFit inc lt rows links
    (sourceBack b) (.var 20) (.var 17) baseState.log (requestData b.orig)
    (.var 27) (requestState b.orig) baseState.current

end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
