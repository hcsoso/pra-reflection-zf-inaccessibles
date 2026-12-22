import TimeTravelZF.CertificateSessionMinimumSeedProposalConditional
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

def Runs (E : Engines) (k : Nat) (u : Term 2) :=
  ∀ G : Term 2, Proof hypotheses (envOk Uniform.width G) → Unary.Continuation E k u G

def runEntry (b : Setup) (E : Engines) (u xs : Term 2) (T : Symbols)
    (hz : b.z.symbol = guardedRoot b.k u) (run : Runs E b.k u) :
    b.engineRead E u xs T :=
  b.readScript E u xs T hz (run _ (((b.z.seedFields b.k (b.seedPorts xs) T).launching b.k).valid 0))

theorem onCatalogue (space : launchWidth b.k ≤ b.reserve)
    (sym : b.scan = E.guardedScan b.k u) (hz : b.z.symbol = guardedRoot b.k u)
    (run : Runs E b.k u) (r : b.returnBatch E u) (s : b.initialBatch E u) :
    (b.afterCode r.code).ScannerOn s.code := by
  intro xs
  let ys := catalogue xs Index.bodies
  let B := b.afterCode r.code
  have le := (Nat.max_le.mp (Nat.max_le.mp space).2).2
  exact ⟨B.readEngine s.code E u ys le sym (b.acceptedBack E u r ys)
    (b.acceptedFront E u r s ys) (B.runEntry E u ys (B.rootSymbols s.code ys) hz run)⟩

variable {d : Nat}
structure Obligations (fit : Space d) where
  start : Facts (frameAt E b.k d u) b.initialSlots LaunchLog.firstWidth
    (b.initialCtx E u) (language b.k) fit
  back : Facts (frameAt E b.k d u) b.returnSlots LaunchLog.launchWidth
    (b.returnCtx E u) (language b.k) fit
  startProof : Pending (frameAt E b.k d u) b.initialSlots LaunchLog.firstWidth
    (b.initialCtx E u) (language b.k) fit
  backProof : Pending (frameAt E b.k d u) b.returnSlots LaunchLog.launchWidth
    (b.returnCtx E u) (language b.k) fit

theorem offers (fit : Space d) (h : b.Obligations E u fit) :
    Nonempty (b.returnBatch E u) ∧ Nonempty (b.initialBatch E u) :=
  ⟨checked E b.k u (Reader.valid b.z b.k (b.seedPorts .zero))
     (ContextCode.returnExpr _ _ _ _ _ _ _ _) (ContextCode.returnOk _ _ _ _ _ _ _ _) h.back h.backProof,
   checked E b.k u (b.z.physicalValid b.k).up.up (ContextCode.firstExpr _ _ _ _ _ _ _)
     (ContextCode.firstOk _ _ _ _ _ _ _ (b.z.physicalValid b.k).up.up) h.start h.startProof⟩

def Ready (b : Setup) :=
  ∃ (E : Engines) (u : Term 2) (d : Nat) (fit : Space d), launchWidth b.k ≤ b.reserve ∧
    b.scan = E.guardedScan b.k u ∧ b.z.symbol = guardedRoot b.k u ∧
    Nonempty (Runs E b.k u) ∧ Nonempty (b.Obligations E u fit)

theorem ofReady (ready : b.Ready)
    (fixed : ∀ B : Setup, B.k = b.k → B.C = b.C → reserveFor b.k ≤ B.reserve →
      Nonempty (B.FixedRows Index.bodies)) : Results b.k := by
  obtain ⟨E,u,d,fit,space,sym,hz,⟨run⟩,⟨h⟩⟩ := ready
  obtain ⟨⟨r⟩,⟨s⟩⟩ := b.offers E u fit h
  obtain ⟨rows⟩ := fixed (b.afterCode r.code) rfl rfl (Nat.max_le.mp space).1
  exact (b.afterCode r.code).ofScanner s.code space rows r.expr s.expr
    (b.onCatalogue E u space sym hz run r s)

theorem usingEngines (k : Nat)
    (assemble : ∀ C : Codes, (∀ D : Dynamic.Session, D.k = k → C.Fueled D) →
      ∃ b : Setup, b.k = k ∧ b.C = C ∧ b.Ready) : Results k := by
  obtain ⟨C,ok,rows⟩ := Fallback.generators k Index.bodies
  obtain ⟨B,hk,hc,r⟩ := assemble C ok
  rw [← hk]
  apply B.ofReady r
  intro D kd cd h
  apply rows D (kd.trans hk) (cd.trans hc)
  rw [kd]
  exact h

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
