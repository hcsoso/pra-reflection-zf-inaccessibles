import TimeTravelZF.CertificateSessionMinimumSeedLaunchBase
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

def baseRows (xs : Term 2) (T : Symbols) :=
  LaunchBase.startRow b.z b.k (b.seedPorts xs) T
    (LaunchBase.arithmetic b.k (b.rootRun xs T).fuel)

def baseChecked (xs : Term 2) (T : Symbols) :=
  LaunchBase.startRow b.z b.k (b.seedPorts xs) T
    (Transfer.checked (b.rootRun xs T).scanner .zero (.var 12) (.var 14))

def launchOrdinary {extra : Nat} (space : baseSpace b.k extra ≤ b.reserve)
    (xs : Term 2) (T : Symbols) (p : b.baseRows xs T) (s : b.baseChecked xs T) :
    b.ordinaryAt xs T := by
  have h := b.baseFits space xs T
  exact b.z.launchBase b.k (b.seedPorts xs) b.readerSend b.readerReply T h.1 h.2.2.1 p s

def requests (X : Term 2 → Symbols → Type) :=
  ∀ H V, b.rootSeedValid seed H → (b.rootPlan seed H).valid V → b.selectedCorrect H V →
    let xs := (b.screened H).selected V
    Nonempty (X xs (b.rootSymbols seed xs))

theorem reduceBase {extra : Nat} (room : routeSpace b.k ≤ b.reserve)
    (space : baseSpace b.k extra ≤ b.reserve) (hb : b.preserved)
    (e : Expressible b.scannerProof) (f : Expressible seed)
    (rows : b.requests seed b.baseRows) (scan : b.requests seed b.baseChecked) :
    (∃ F, Nonempty (Proof [] (Uniform.law (Checked.checker b.k) (Target.statement b.k) F))) ∧
    (∃ F, Nonempty (Proof [] (Uniform.unaryLaw (Checked.checker b.k) (Uniform.atArity (Target.statement b.k)) F))) := by
  refine b.reduceChecked seed room hb e f ?_
  intro H V h j good
  let xs := (b.screened H).selected V
  obtain ⟨r⟩ := rows H V h j good
  obtain ⟨s⟩ := scan H V h j good
  exact ⟨b.launchOrdinary space xs (b.rootSymbols seed xs) r s⟩

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
