import TimeTravelZF.CertificateTransferHistory

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Standard
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend expr)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}

open Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
variable {G : Ambient Δ w}

def fixedHistory (v : Admissible Δ σ w) (u : Populated G) {A : Formula m}
    (h : HistoryInduction.Proof L [] A) :
    HistoryRow L Δ w (G.tail 0) (Pattern.form σ A) := by
  rw [← pattern]
  exact transferTI v u h

def cutoff (v : Admissible Δ σ w) (u : Populated G) (k : Nat) (pol : Program 3)
    (c a : Term m) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (Pattern.form σ (Restart.Cutoff.failure k pol (Launch.root k c a))) :=
  fixedHistory v u (Restart.Cutoff.missed k pol c a)

end TimeTravelZF.Arithmetic.Certificate.Template.Standard

namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Inaccessible Inaccessible.Induction
open Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Template (HistoryRow)
variable (z : Fields) (k : Nat)

def cutoff (pol : Program 3) (c a : Term 29) :
    HistoryRow (language k) hypotheses (FamilyCode.inner width) ((z.opened k).tail 0)
      (z.localForm k (Restart.Cutoff.failure k pol (Launch.root k c a))) :=
  Template.Standard.cutoff (Template.Root.fields k width z.symbol)
    (Template.Standard.populated (z.withSaved k).outer (z.contentsOk k)) k pol c a

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
