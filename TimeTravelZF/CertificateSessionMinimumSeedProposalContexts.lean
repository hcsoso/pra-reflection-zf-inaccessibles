import TimeTravelZF.CertificateSessionMinimumSeedProposalJoint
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

def afterCode (r : Term 2 → Term 2) : Setup := { b with scannerProof := r }
def returnCtx := ContextCode.returning b.k b.C b.ports b.z b.readerSend b.readerReply b.orig
  (E.guardedScan b.k u)
def returnSlots := Reader.slots b.z b.k (b.seedPorts .zero)
def initialSlots := extend (extend b.rootSlots)
def initialCtx := ContextCode.first b.k b.C b.ports b.z (E.guardedScan b.k u) b.initialSlots
  (b.seedAssumptions b.fixedArgs)

abbrev returnBatch := Batch (language b.k) LaunchLog.launchWidth (b.returnCtx E u)
  (fun _ => goalAt E b.k u b.returnSlots)
abbrev initialBatch := Batch (language b.k) LaunchLog.firstWidth (b.initialCtx E u)
  (fun _ => goalAt E b.k u b.initialSlots)


variable {d : Nat}
def returnCases (fit : Space d) := Cases (frameAt E b.k d u) b.returnSlots LaunchLog.launchWidth
  (b.returnCtx E u) (language b.k) fit
def startBranches (fit : Space d) := Cases (frameAt E b.k d u) b.initialSlots LaunchLog.firstWidth
  (b.initialCtx E u) (language b.k) fit

theorem returningProof (fit : Space d) (c : b.returnCases E u fit) :
    Nonempty (b.returnBatch E u) :=
  close E b.k u fit (Reader.valid b.z b.k (b.seedPorts .zero))
    (ContextCode.returnExpr _ _ _ _ _ _ _ _) (ContextCode.returnOk _ _ _ _ _ _ _ _) c

theorem initialProof (fit : Space d) (c : b.startBranches E u fit) :
    Nonempty (b.initialBatch E u) :=
  let v := (b.z.physicalValid b.k).up.up
  close E b.k u fit v (ContextCode.firstExpr _ _ _ _ _ _ _) (ContextCode.firstOk _ _ _ _ _ _ _ v) c

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
