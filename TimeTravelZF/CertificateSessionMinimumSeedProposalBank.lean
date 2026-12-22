import TimeTravelZF.CertificateSessionMinimumSeedProposalRestricted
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

theorem changeFrame {F : Term 2 → Slot 2} (h : Frame F) :
    Frame (fun xs => F (full xs)) := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨q,hq⟩ := Suffix.fullExpr
  let τ := Search.triple (.var (n := 3) 0) (.var 1) q
  have key (xs : Term 2) : (fun i => (τ i).subst (bind xs)) = bind (full xs) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases (hq xs) (fun j => Fin.elim0 j))) i
  refine ⟨Rename.slot τ T,fun xs => ?_⟩
  refine Eq.trans ?_ (ht (full xs))
  unfold Rename.slot
  simp only [Specialize.termComp,key]

def bank := Sheet.tableSlot b (fun _ => b.scan)
def baseLog (xs : Term 2) := actualLog b.k b.C b.ports b.z (fun _ => b.scan) xs
def baseFirst (xs : Term 2) := ((baseLog b xs).launching b.k).tail 2
def baseBack (xs : Term 2) := ((baseLog b xs).opened b.k).tail 2
def origin (xs : Term 2) := baseFirst b (full xs)
def resume (xs : Term 2) := baseBack b (full xs)

theorem bankFrame : Frame (bank b) :=
  changeFrame (searchFrame b.k b.C b.ports b.z (fun _ => b.scan) (Expressible.const _))

def bankGood (xs : Term 2) : (bank b xs).Good hypotheses :=
  frameOK b.k b.C b.ports b.z (fun _ => b.scan) (full xs)

theorem baseFirstExpr : Expressible (baseFirst b) :=
  Expressible.starting b.k b.z (searchTest b.k b.C b.ports b.z (fun _ => b.scan))
    (Expressible.journal b.k b.z (searchFrame b.k b.C b.ports b.z (fun _ => b.scan)
      (Expressible.const _)) (searchScreen b.k b.C b.ports b.z (fun _ => b.scan)))

theorem baseBackExpr : Expressible (baseBack b) :=
  Expressible.opened b.k b.z (searchTest b.k b.C b.ports b.z (fun _ => b.scan))
    (Expressible.journal b.k b.z (searchFrame b.k b.C b.ports b.z (fun _ => b.scan)
      (Expressible.const _)) (searchScreen b.k b.C b.ports b.z (fun _ => b.scan))) 1

def sourceStart : Stack (bank b) b.initialSlots firstWidth (origin b) :=
  ⟨bankFrame b, Suffix.compose (f := baseFirst b) (g := full) (baseFirstExpr b) Suffix.fullExpr,
   bankGood b, (b.z.physicalValid b.k).up.up, fun xs => ((baseLog b (full xs)).launching b.k).valid 2⟩

def sourceBack : Stack (bank b) b.returnSlots LaunchLog.launchWidth (resume b) :=
  ⟨bankFrame b, Suffix.compose (f := baseBack b) (g := full) (baseBackExpr b) Suffix.fullExpr,
   bankGood b, Reader.valid b.z b.k (b.seedPorts .zero),
   fun xs => ((baseLog b (full xs)).opened b.k).valid 2⟩

end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
