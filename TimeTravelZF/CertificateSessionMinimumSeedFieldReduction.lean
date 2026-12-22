import TimeTravelZF.CertificateSessionMinimumSeedFieldMounted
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


def rowsFor {extra : Nat} (space : baseSpace b.k extra ≤ b.reserve)
    (cap : LaunchBase.rowsWidth b.k ≤ extra) (xs : Term 2) (T : Symbols) :
    b.baseRows xs T :=
  LaunchBase.launchRows b.z b.k (b.seedPorts xs) b.readerSend b.readerReply T
    (Nat.le_trans cap (b.baseFits space xs T).2.2.2)

theorem reduceScanner {extra : Nat} (room : routeSpace b.k ≤ b.reserve)
    (space : baseSpace b.k extra ≤ b.reserve) (hb : b.preserved)
    (e : Expressible b.scannerProof) (f : Expressible seed)
    (cap : LaunchBase.rowsWidth b.k ≤ extra) (scan : b.requests seed b.baseChecked) :
    (∃ F, Nonempty (Proof [] (Uniform.law (Checked.checker b.k) (Target.statement b.k) F))) ∧
    (∃ F, Nonempty (Proof [] (Uniform.unaryLaw (Checked.checker b.k) (Uniform.atArity (Target.statement b.k)) F))) := by
  refine b.reduceBase seed room space hb e f ?_ scan
  intro H V _ _ _
  exact ⟨b.rowsFor space cap _ _⟩

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
