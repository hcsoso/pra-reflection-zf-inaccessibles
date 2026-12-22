import TimeTravelZF.CertificateSessionMinimumSeedReduction
import TimeTravelZF.CertificateSessionMinimumSeedPhysicalAnswer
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
set_option maxHeartbeats 175000
set_option maxRecDepth 9000
set_option pp.maxSteps 160

variable (b : Setup) (seed : Term 2 → Term 2) (H V : OpenData 33)

open Uniform.Fields
open Inaccessible.Induction.Provenance
open Admission.Verify.Issue.Journal.Return.Blueprint

theorem generalSize (k : Nat) (C : Codes) (P : Slot.Ports) (z : Uniform.Fields)
    (xs : Term 2) (T : Symbols) :
    (z.seedFrame k (servicePorts k (searchPorts k C P xs)) T).arity = d k C P z := by
  simp only [seedFrame,d,slotAt,fieldsAt,channelsAt,channels,variablePorts,
    Uniform.Fields.frame,Uniform.Fields.bind,Slot.Ports.slots,fullPorts,responsePorts,
    modePorts,launchPorts,servicePorts,searchPorts,Searches.ports,Slot.Ports.guarded,
    receiverPorts,Slot.Ports.sized,reserveScreen,Catalogue.synchronized,cataloguePorts]

/-- The only launch argument that uses the session is the auxiliary
router word. Its two parameters are the level and the fuel marker. -/
def fixedArgs := Uniform.Fields.SeedInput.args b.session

def rootSlots := b.z.physicalSlots b.k

def rootRun (xs : Term 2) (T : Symbols) :=
  b.z.seedRun b.k (b.seedPorts xs) b.readerSend b.readerReply T.scan (.zero 2)

theorem rootWidth (xs : Term 2) (T : Symbols) :
    (b.z.seedFrame b.k (b.seedPorts xs) T).arity = b.width :=
  generalSize b.k b.C b.ports b.z xs T

theorem rootFuel (xs : Term 2) (T : Symbols) : (b.rootRun xs T).fuel = b.session.fuel :=
  congrArg (fun d => Slot.unaryMark (.zero d)) (b.rootWidth xs T)

def argsOf (k : Nat) (p : Program 1) :=
  SeedInput.args ⟨k,p,.zero 1,.zero 1,.zero 1,.zero 3,.zero 3,.zero 3,.zero 2⟩

theorem argsAt (xs : Term 2) (T : Symbols) :
    Uniform.Fields.SeedInput.args (b.rootRun xs T) = b.fixedArgs :=
  congrArg (argsOf b.k) (b.rootFuel xs T)

def ordinaryAt (xs : Term 2) (T : Symbols) :=
  HistoryRow (language b.k) hypotheses Uniform.width
    (((b.z.seedFields b.k (b.seedPorts xs) T).launching b.k).tail 0)
    ((b.z.seedFrame b.k (b.seedPorts xs) T).form b.rootSlots
      (Uniform.Fields.SeedInput.requirement (b.rootRun xs T)))

def ordinaryEntry (xs : Term 2) (T : Symbols) (space : Slot.formulaPeak (routeSchema b.k) < b.width)
    (source : b.ordinaryAt xs T) :
    b.z.seedEntry b.k (b.seedPorts xs) b.readerSend b.readerReply T b.fixedArgs b.rootSlots := by
  rw [← b.argsAt xs T]
  have h := b.rootWidth xs T
  exact b.z.buildEntry b.k (b.seedPorts xs) b.readerSend b.readerReply T b.rootSlots
    (b.z.physicalValid b.k) (h.symm ▸ space) source

def rootSymbols (xs : Term 2) := b.seedSymbols b.fixedArgs b.rootSlots seed xs
def checkedOrdinary :=
  let xs := (b.screened H).selected V
  b.ordinaryAt xs (b.rootSymbols seed xs)

def checkedEntry (space : Slot.formulaPeak (routeSchema b.k) < b.width)
    (source : b.checkedOrdinary seed H V) :
    (b.screened H).entryAt b.fixedArgs b.rootSlots seed V :=
  b.ordinaryEntry ((b.screened H).selected V) (b.rootSymbols seed ((b.screened H).selected V)) space source

def ordinaryAnswer (xs : Term 2) (T : Symbols) :
    b.z.seedAnswer b.k (b.seedPorts xs) b.readerSend b.readerReply T b.fixedArgs b.rootSlots := by
  rw [← b.argsAt xs T]
  exact b.z.physicalAnswer b.k (b.seedPorts xs) b.readerSend b.readerReply T

def checkedAnswer : (b.screened H).answerAt b.fixedArgs b.rootSlots seed V :=
  b.ordinaryAnswer ((b.screened H).selected V) (b.rootSymbols seed ((b.screened H).selected V))

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
