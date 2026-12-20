import TimeTravelZF.CertificateArchiveCertificates

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Stable Admissible Populated)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}
variable (slot : Slot 2)

open Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
variable {G : Ambient Δ w}


open Restart.Cutoff.Guarded


open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → prefixTest
open Inaccessible.Induction.Transfer.Funded (Model Packed.input Packed.fuel)
open Inaccessible.Induction.Countdown renaming lifted → upR
open TreeScan.Travel
set_option maxHeartbeats 4000000

open Dynamic
variable (D : Session)


theorem weakenActive (x y z : Term m) :
    (D.active x y z).weaken = D.active (rise x) (rise y) (rise z) := by
  unfold Formula.weaken
  rw [← Formula.subst_var ((D.active x y z).rename _), Formula.subst_rename,Session.activeSub]
  simp only [rise,← Term.subst_rename,Term.subst_var]

def trial (B : Formula m) (x y z : Term m) :=
  [D.active (rise x) (rise y) (rise z), B.weaken, D.missed (rise x) (.var 0)]

def trialScope (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) :=
  slot.stack ok v.up G.up (trial D B x y z)

def trialPopulated (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) :
    Populated (slot.trialScope D ok v G B x y z) :=
  Template.Standard.populated _ _

def underTrial (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) {C : Formula (m+1)}
    (h : Procedure slot (trial D B x y z) C) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      ((slot.trialScope D ok v G B x y z).tail 0) (slot.form (extend σ) C) := by
  unfold trialScope
  rw [slot.stackEq]
  exact Row.history (h.run ok v.up G.up) _

def trialEnd (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (bounds : Room D.k slot) (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (B : Formula m) (x y z : Term m)
    (h : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      ((slot.trialScope D ok v G B x y z).tail 0) bottom) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (.imp B (D.active x y z).neg)) := by
  let C := D.missed (rise x) (.var 0)
  let A := Formula.imp B (D.active x y z).neg
  have row : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      (G.up.tail 0) (slot.form (extend σ) (.imp C A.weaken)) := by
    have e : A.weaken = Formula.imp B.weaken (D.active (rise x) (rise y) (rise z)).neg := by
      rw [← weakenActive]
      rfl
    rw [e]
    unfold trialScope at h
    rw [slot.stackEq] at h
    exact h.discharge.discharge.discharge
  have all := slot.universal (L := Inaccessible.Induction.language D.k) ok v u []
    (B := .imp C A.weaken) row
  let rule := Procedure.small (slot := slot) bounds.wide (consequence C A)
  exact HistoryRow.apply (HistoryRow.apply (Row.history (rule.run ok v G) _) all)
    (slot.sessionStop D ok v u bounds compat x)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
