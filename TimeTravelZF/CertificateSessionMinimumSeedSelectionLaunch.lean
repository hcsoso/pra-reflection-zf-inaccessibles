import TimeTravelZF.CertificateSessionMinimumSeedSelectionInput
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open Program PRLogic PRA Parameter
open Pattern (Slots extend)
open Uniform (hypotheses width)
open Uniform.Fields (SeedArgs servicePorts)
open Template.Standard (Admissible)
set_option maxHeartbeats 950000
set_option maxRecDepth 9000
set_option pp.maxSteps 140

variable (b : Setup) (a : SeedArgs) (σ : Slots 2 29) (seed : Term 2 → Term 2)


variable (v : Admissible hypotheses σ Uniform.width) (H V : OpenData 33)


open Uniform Uniform.Fields
open Inaccessible Inaccessible.Induction
variable (L : Aux.Ctx)

def chosenLog :=
  let p := b.jointly a σ seed
  actualLog b.k b.C b.ports b.z
    (scanning b.k b.C b.ports b.z b.rest b.back b.orig b.scan p.scannerProof)
    (b.entire H L V)

def chosenEntry :=
  let xs := b.entire H L V
  b.z.seedEntry b.k (b.seedPorts xs) b.readerSend b.readerReply (b.seedSymbols a σ seed xs) a σ

def chosenAnswer :=
  let xs := b.entire H L V
  b.z.seedAnswer b.k (b.seedPorts xs) b.readerSend b.readerReply (b.seedSymbols a σ seed xs) a σ

def chosenLaunch (fixed : b.FixedRows L) (first : b.seedValid a σ seed v H)
    (entry : b.chosenEntry a σ seed H V L) (answer : b.chosenAnswer a σ seed H V L) :
    (b.chosenLog a σ seed H V L).Launch b.k := by
  let xs := b.entire H L V
  let sym := b.seedSymbols a σ seed xs
  let check := checkedSeed b.k b.C b.ports b.z b.readerSend b.readerReply b.orig b.scan
    b.scannerProof (extend (extend σ)) (b.seedAssumptions a) seed xs v.up.up
  let row := b.seedMinimumRows a σ seed v H L V first fixed
  let depart := b.z.seedService b.k (searchPorts b.k b.C b.ports xs) b.rest b.back
    sym a σ (selector b.k b.C b.ports b.z) (minimum b.k b.C b.ports b.z)
    v check entry row
  exact b.z.seedLaunch b.k (b.seedPorts xs) b.readerSend b.readerReply sym a σ v depart answer

def chosenOpen (fixed : b.FixedRows L) (last : (b.jointly a σ seed).valid V) :
    (b.chosenLog a σ seed H V L).OpenCase b.k := by
  let xs := b.entire H L V
  let code := (b.jointly a σ seed).scannerProof
  let scan := scanning b.k b.C b.ports b.z b.rest b.back b.orig b.scan code
  let row := b.returnMinimumRows H L V scan fixed (fun _ => rfl) last
  exact b.z.serviceCandidateRestart b.k (searchPorts b.k b.C b.ports xs) b.rest b.back
    b.orig b.scan (code xs) (selector b.k b.C b.ports b.z) (minimum b.k b.C b.ports b.z) row

def chosenPlan (fixed : b.FixedRows L) (first : b.seedValid a σ seed v H)
    (last : (b.jointly a σ seed).valid V)
    (entry : b.chosenEntry a σ seed H V L) (answer : b.chosenAnswer a σ seed H V L) :=
  let log := b.chosenLog a σ seed H V L
  log.controllerPlan b.k (Template.Boot.edgeOk b.k Uniform.width log.symbol)
    (b.chosenLaunch a σ seed v H V L fixed first entry answer)
    (log.closeReturn b.k (b.chosenOpen a σ seed H V L fixed last))

def chosenCanonical (fixed : b.FixedRows L) (first : b.seedValid a σ seed v H)
    (last : (b.jointly a σ seed).valid V)
    (entry : b.chosenEntry a σ seed H V L) (answer : b.chosenAnswer a σ seed H V L) :
    Proof [] (unaryLaw (Checked.checker b.k) (atArity (Target.statement b.k))
      (b.chosenPlan a σ seed v H V L fixed first last entry answer).generator) :=
  (b.chosenLog a σ seed H V L).checkedGenerator b.k
    (b.chosenLaunch a σ seed v H V L fixed first entry answer)
    (b.chosenOpen a σ seed H V L fixed last)

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
