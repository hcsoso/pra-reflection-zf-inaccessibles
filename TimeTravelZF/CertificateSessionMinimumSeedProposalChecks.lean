import TimeTravelZF.CertificateSessionMinimumSeedProposalContexts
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
set_option maxHeartbeats 50000
set_option maxRecDepth 2400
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



def passAt {w g a code : Term 2} (p : Proposal (language b.k) 2)
    (ec : p.code = code) (ew : p.width = w) (eg : p.context = g) (ea : p.goal = a)
    (h : Proof hypotheses ((rules (language b.k)).ok code w g a)) : b.passes p := by
  subst code w g a
  exact h


theorem independent (z : Uniform.Fields) (k : Nat) (P Q : Slot.Ports) :
    Reader.slots z k P = Reader.slots z k Q := by
  have h : (Reader.fields z k P).symbol = (Reader.fields z k Q).symbol := rfl
  unfold Reader.slots Uniform.Fields.input
  exact congrArg (fun s => extend (extend (Layout.slotsFor k (RootCode.root Uniform.width s)))) h

theorem returnSlotsEq (xs : Term 2) :
    Reader.slots b.z b.k (b.seedPorts xs) = b.returnSlots :=
  independent b.z b.k (b.seedPorts xs) (b.seedPorts .zero)

theorem returnGoal (r : b.returnBatch E u) (xs : Term 2) :
    ((b.afterCode r.code).engineBack E u xs).goal = goalAt E b.k u b.returnSlots :=
  Eq.trans (show ((b.afterCode r.code).engineBack E u xs).goal =
    goalAt E b.k u (Reader.slots b.z b.k (b.seedPorts xs)) from rfl)
    (congrArg (goalAt E b.k u) (b.returnSlotsEq xs))

def acceptedBack (r : b.returnBatch E u) (xs : Term 2) :
    (b.afterCode r.code).passes ((b.afterCode r.code).engineBack E u xs) :=
  (b.afterCode r.code).passAt (w := LaunchLog.launchWidth) (g := b.returnCtx E u xs)
    (a := goalAt E b.k u b.returnSlots) (code := r.code xs)
    ((b.afterCode r.code).engineBack E u xs) rfl rfl rfl (b.returnGoal E u r xs) (r.check xs)

def acceptedFront (r : b.returnBatch E u) (s : b.initialBatch E u) (xs : Term 2) :
    (b.afterCode r.code).passes ((b.afterCode r.code).engineFront s.code E u xs) :=
  (b.afterCode r.code).passAt (w := LaunchLog.firstWidth) (g := b.initialCtx E u xs)
    (a := goalAt E b.k u b.initialSlots) (code := s.code xs)
    ((b.afterCode r.code).engineFront s.code E u xs) rfl rfl rfl rfl (s.check xs)

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
