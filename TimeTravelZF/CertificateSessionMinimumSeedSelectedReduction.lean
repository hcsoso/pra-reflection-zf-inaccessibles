import TimeTravelZF.CertificateSessionMinimumSeedSelectedAnswer
import TimeTravelZF.CertificateSessionMinimumSeedFallbackGenerators
import TimeTravelZF.CertificateSessionMinimumContextTableBatch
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



open Uniform.Fields
open Inaccessible.Induction.Provenance
open Admission.Verify.Issue.Journal.Return.Blueprint
variable (b : Setup) (seed : Term 2 → Term 2)



open Inaccessible.Induction.Transfer (Index.bodies)
open Uniform (law unaryLaw atArity)

def Results (k : Nat) :=
  ∃ F : Program 2,
    Nonempty (Proof [] (law (Checked.checker k) (Target.statement k) F)) ∧
    Nonempty (Proof [] (unaryLaw (Checked.checker k) (atArity (Target.statement k)) (atArity F)))

/-- Both checks specialize a single binary generator. No evaluation of the
    restart search inside PRA is assumed. -/
theorem selectedResults (H V : OpenData 33) (L : Aux.Ctx)
    (fixed : b.FixedRows L)
    (first : b.seedValid b.fixedArgs b.rootSlots seed (b.z.physicalValid b.k) H)
    (last : (b.jointly b.fixedArgs b.rootSlots seed).valid V)
    (entry : b.chosenEntry b.fixedArgs b.rootSlots seed H V L) : Results b.k := by
  let a := b.fixedArgs
  let σ := b.rootSlots
  let v := b.z.physicalValid b.k
  let answer := b.selectedAnswer seed H V L
  let log := b.chosenLog a σ seed H V L
  let start := b.chosenLaunch a σ seed v H V L fixed first entry answer
  let op := b.chosenOpen a σ seed H V L fixed last
  let p := b.chosenPlan a σ seed v H V L fixed first last entry answer
  refine ⟨p.binaryProgram,⟨?_⟩,⟨b.chosenCanonical a σ seed v H V L fixed first last entry answer⟩⟩
  exact p.arbitraryArity (log.priceOk b.k _ _) (log.propertyOk b.k _ _)
    (log.startProof b.k (Template.Boot.edgeOk b.k Uniform.width log.symbol) start).check
    (log.escapeProof b.k (log.closeReturn b.k op)).check

def ScannerOn (b : Setup) (seed : Term 2 → Term 2) :=
  ∀ xs : Term 2,
    let ys := catalogue xs Index.bodies
    Nonempty (b.baseChecked ys (b.rootSymbols seed ys))

def launchWidth (k : Nat) :=
  max (reserveFor k) (max (routeSpace k) (baseSpace k (LaunchBase.rowsWidth k)))

theorem ofScanner (h : launchWidth b.k ≤ b.reserve)
    (fixed : b.FixedRows Index.bodies)
    (e : Expressible b.scannerProof) (f : Expressible seed)
    (scan : b.ScannerOn seed) : Results b.k := by
  obtain ⟨H,V,first,last⟩ := b.templates b.fixedArgs b.rootSlots seed (b.z.physicalValid b.k) e f
  obtain ⟨chk⟩ := scan (b.twice H Index.bodies V)
  obtain ⟨room,space⟩ := Nat.max_le.mp (Nat.max_le.mp h).2
  exact b.selectedResults seed H V Index.bodies fixed first last
    (b.selectedEntry seed H V Index.bodies room space (Nat.le_refl _) chk)

/-- Choose all four restart programs first. The remaining scanner proof
    may use the physical gate generator and the width bound. -/
theorem reduceToTable (k : Nat) :
    ∃ C : Codes, (∀ D : Dynamic.Session, D.k = k → C.Fueled D) ∧
      ∀ (b : Setup) (seed : Term 2 → Term 2), b.k = k → b.C = C →
        launchWidth b.k ≤ b.reserve → Expressible b.scannerProof → Expressible seed →
        b.ScannerOn seed → Results k := by
  obtain ⟨C,ok,rows⟩ := Fallback.generators k Index.bodies
  refine ⟨C,ok,?_⟩
  intro B s hk hc h e f scan
  obtain ⟨fixed⟩ := rows B hk hc (Nat.max_le.mp h).1
  rw [← hk]
  exact B.ofScanner s h fixed e f scan

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
