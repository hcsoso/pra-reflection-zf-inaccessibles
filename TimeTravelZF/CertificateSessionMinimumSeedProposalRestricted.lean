import TimeTravelZF.CertificateSessionMinimumSeedProposalReindex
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

abbrev Back := Compiled (language b.k) LaunchLog.launchWidth (b.returnCtx E u)
  (fun _ => goalAt E b.k u b.returnSlots)
abbrev Front := Compiled (language b.k) LaunchLog.firstWidth (b.initialCtx E u)
  (fun _ => goalAt E b.k u b.initialSlots)

theorem goalEq (r : Back b E u) (xs : Term 2) :
    ((b.afterCode r.code).engineBack E u xs).goal = goalAt E b.k u b.returnSlots :=
  Eq.trans (show ((b.afterCode r.code).engineBack E u xs).goal =
    goalAt E b.k u (Reader.slots b.z b.k (b.seedPorts xs)) from rfl)
    (congrArg (goalAt E b.k u) (b.returnSlotsEq xs))

def before (r : Back b E u) (xs : Term 2) :
    (b.afterCode r.code).passes ((b.afterCode r.code).engineBack E u (full xs)) :=
  (b.afterCode r.code).passAt (w := LaunchLog.launchWidth) (g := b.returnCtx E u (full xs))
    (a := goalAt E b.k u b.returnSlots) (code := r.code (full xs))
    ((b.afterCode r.code).engineBack E u (full xs)) rfl rfl rfl (goalEq b E u r (full xs)) (r.valid xs)

def after (r : Back b E u) (s : Front b E u) (xs : Term 2) :
    (b.afterCode r.code).passes ((b.afterCode r.code).engineFront s.code E u (full xs)) :=
  (b.afterCode r.code).passAt (w := LaunchLog.firstWidth) (g := b.initialCtx E u (full xs))
    (a := goalAt E b.k u b.initialSlots) (code := s.code (full xs))
    ((b.afterCode r.code).engineFront s.code E u (full xs)) rfl rfl rfl rfl (s.valid xs)

theorem scanned (space : launchWidth b.k ≤ b.reserve)
    (sym : b.scan = E.guardedScan b.k u) (hz : b.z.symbol = guardedRoot b.k u)
    (run : Runs E b.k u) (r : Back b E u) (s : Front b E u) :
    (b.afterCode r.code).ScannerOn s.code := by
  intro xs
  let ys := full xs
  let B := b.afterCode r.code
  have le := (Nat.max_le.mp (Nat.max_le.mp space).2).2
  exact ⟨B.readEngine s.code E u ys le sym (before b E u r xs)
    (after b E u r s xs) (B.runEntry E u ys (B.rootSymbols s.code ys) hz run)⟩

def entering (xs : Term 2) := b.initialCtx E u (full xs)
def returning (xs : Term 2) := b.returnCtx E u (full xs)

def restrictedStack {F : Term 2 → Slot 2} {σ : Pattern.Slots 2 31} {w : Term 2}
    {G : Term 2 → Term 2} (s : Stack F σ w G) : Stack F σ w (fun xs => G (full xs)) :=
  ⟨s.frame,Suffix.compose (f := G) (g := full) s.expr Suffix.fullExpr,
    s.good,s.valid,fun xs => s.ctx (full xs)⟩

def frontStack (d : Nat) :
    Stack (frameAt E b.k d u) b.initialSlots LaunchLog.firstWidth (entering b E u) :=
  restrictedStack (G := b.initialCtx E u) (ScanTable.LaunchCode.Joint.port E b.k d u
    (b.z.physicalValid b.k).up.up (ContextCode.firstExpr _ _ _ _ _ _ _)
    (ContextCode.firstOk _ _ _ _ _ _ _ (b.z.physicalValid b.k).up.up))

def backStack (d : Nat) :
    Stack (frameAt E b.k d u) b.returnSlots LaunchLog.launchWidth (returning b E u) :=
  restrictedStack (G := b.returnCtx E u) (ScanTable.LaunchCode.Joint.port E b.k d u
    (Reader.valid b.z b.k (b.seedPorts .zero)) (ContextCode.returnExpr _ _ _ _ _ _ _ _)
    (ContextCode.returnOk _ _ _ _ _ _ _ _))

structure Obligations (fit : Space d) where
  start : Facts (frameAt E b.k d u) b.initialSlots LaunchLog.firstWidth
    (entering b E u) (language b.k) fit
  back : Facts (frameAt E b.k d u) b.returnSlots LaunchLog.launchWidth
    (returning b E u) (language b.k) fit
  startProof : Pending (frameAt E b.k d u) b.initialSlots LaunchLog.firstWidth
    (entering b E u) (language b.k) fit
  backProof : Pending (frameAt E b.k d u) b.returnSlots LaunchLog.launchWidth
    (returning b E u) (language b.k) fit

theorem offers (fit : Space d) (h : Obligations b E u fit) :
    Nonempty (Back b E u) ∧ Nonempty (Front b E u) :=
  by
    let f := frontStack b E u d
    let r := backStack b E u d
    obtain ⟨back⟩ := checked E b.k u r.valid r.expr r.ctx h.back h.backProof
    obtain ⟨front⟩ := checked E b.k u f.valid f.expr f.ctx h.start h.startProof
    exact ⟨Suffix.compile (f := b.returnCtx E u) (g := fun _ => goalAt E b.k u b.returnSlots) back,
      Suffix.compile (f := b.initialCtx E u) (g := fun _ => goalAt E b.k u b.initialSlots) front⟩

def Ready (b : Setup) :=
  ∃ (E : Engines) (u : Term 2) (d : Nat) (fit : Space d), launchWidth b.k ≤ b.reserve ∧
    b.scan = E.guardedScan b.k u ∧ b.z.symbol = guardedRoot b.k u ∧
    Nonempty (Runs E b.k u) ∧ Nonempty (Obligations b E u fit)

theorem ofReady (ready : Ready b)
    (fixed : ∀ B : Setup, B.k = b.k → B.C = b.C → reserveFor b.k ≤ B.reserve →
      Nonempty (B.FixedRows Index.bodies)) : Results b.k := by
  obtain ⟨E,u,d,fit,space,sym,hz,⟨run⟩,⟨h⟩⟩ := ready
  obtain ⟨⟨r⟩,⟨s⟩⟩ := offers b E u fit h
  obtain ⟨rows⟩ := fixed (b.afterCode r.code) rfl rfl (Nat.max_le.mp space).1
  exact (b.afterCode r.code).ofScanner s.code space rows r.expr s.expr
    (scanned b E u space sym hz run r s)

theorem usingEngines (k : Nat)
    (assemble : ∀ C : Codes, (∀ D : Dynamic.Session, D.k = k → C.Fueled D) →
      ∃ b : Setup, b.k = k ∧ b.C = C ∧ Ready b) : Results k := by
  obtain ⟨C,ok,rows⟩ := Fallback.generators k Index.bodies
  obtain ⟨B,hk,hc,r⟩ := assemble C ok
  rw [← hk]
  apply ofReady B r
  intro D kd cd h
  apply rows D (kd.trans hk) (cd.trans hc)
  rw [kd]
  exact h

end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
