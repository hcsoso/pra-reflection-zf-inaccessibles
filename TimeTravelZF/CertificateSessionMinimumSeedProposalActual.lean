import TimeTravelZF.CertificateSessionMinimumSeedProposalMoving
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

def startList (D : Dynamic.Session) :=
  let a := SeedInput.args D
  PhysicalSource.start D a.p a.labels a.base a.aux a.table a.src

def returnList (orig : Term 29) (D : Dynamic.Session) :=
  PhysicalSource.returning D (.var 20) (.var 17) baseState.log (requestData orig)
    (.var 27) (requestState orig) baseState.current

def startBudget (k : Nat) : Rows (fun S => startList (realize k (parts k) S)) :=
  Moving.start k (parts k) (.var 20) (.var 17)
    (Moving.input (.var 20) (.var 17) (.var 10)
      (Moving.prepared k (s := fun _ => .zero 1) (t := fun _ => .zero 1) (q := fun _ => .zero 1)
        (u := fun _ => .zero 3) (v := fun _ => .zero 3) (c := fun _ => .zero 3)
        Slot.Shared.baseHead (.var 20) (.var 11) (.var 12) (.var 13) (.var 14)
        (.var 15) (.var 16) (.var 10) (.var 19) baseState.current) baseState.current)
    (.var 27) baseState.current

def backBudget (k : Nat) (orig : Term 29) :
    Rows (fun S => returnList orig (realize k (parts k) S)) :=
  Slot.Shared.Visible.returning k (parts k) (.var 20) (.var 17) (launchInput orig)
    (.var 27) (requestState orig) baseState.current

def needed (k : Nat) (orig : Term 29) :=
  max (startBudget k).width (backBudget k orig).width

theorem standardEq (gt : 7 < b.width) : standard b.k b.width gt = b.session := rfl

theorem seedEq : startList b.session = b.seedAssumptions b.fixedArgs := rfl

def readerForm (k d : Nat) (gt : 7 < d) (send reply : Program 3) : Dynamic.Session :=
  let raw := Slot.unaryMark (.proj (⟨2,by omega⟩ : Fin d))
  let gate := Slot.unaryMark (.proj (⟨0,by omega⟩ : Fin d))
  ⟨k,Slot.unaryMark (.zero d),Mode.Screen.site k raw gate,Mode.Screen.ordinary k raw,
    Frozen.requestInit,send,reply,Slot.marker d,.zero 2⟩

def sizeAt (z : Uniform.Fields) (k : Nat) (P : Slot.Ports) :=
  ((Reader.fields z k P).frame k (Reader.frame k P)).arity

theorem readerFormEq (z : Uniform.Fields) (k : Nat) (P : Slot.Ports)
    (send reply : Program 3) (gt : 7 < sizeAt z k P) :
    readerForm k (sizeAt z k P) gt send reply = Reader.session z k P send reply := rfl

theorem sameSize (xs : Term 2) : sizeAt b.z b.k (b.seedPorts xs) = b.width := by
  simp only [sizeAt,Reader.frame,probePorts,Setup.seedPorts,Setup.width, MinimumFold.Pack.Physical.d,
    MinimumFold.Pack.slotAt, Uniform.Fields.frame,Slot.Ports.slots, MinimumFold.Pack.channelsAt,
    MinimumFold.Pack.variablePorts, MinimumFold.Pack.searchPorts,Setup.ports,
    Uniform.Fields.bind,Admission.Verify.Issue.Journal.Return.Blueprint.channels,
    Uniform.Fields.modePorts, Uniform.Fields.launchPorts, Uniform.Fields.servicePorts,
    Uniform.Fields.Searches.ports,Dynamic.Session.PhysicalLaunch.ports, Uniform.Fields.fullPorts,
    Uniform.Fields.responsePorts,Slot.Ports.guarded,Catalogue.synchronized,
    Uniform.Fields.reserveScreen,Uniform.Fields.receiverPorts,Uniform.Fields.cataloguePorts,Slot.Ports.sized]

theorem readerSession (xs : Term 2) (gt : 7 < b.width) : b.session =
    Reader.session b.z b.k (b.seedPorts xs) b.readerSend b.readerReply := by
  rw [← readerFormEq _ _ _ _ _ ((sameSize b xs).symm ▸ gt)]
  simp only [sameSize]
  rfl

theorem readerEq (xs : Term 2) (gt : 7 < b.width) : returnList b.orig b.session =
    Reader.assumptions b.z b.k (b.seedPorts xs) b.readerSend b.readerReply b.orig :=
  congrArg (returnList b.orig) (readerSession b xs gt)

end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
