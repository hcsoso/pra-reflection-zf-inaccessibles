import TimeTravelZF.CertificateSessionFinalNone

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


/-- Eliminate a witness while retaining any conclusion in the outer variables. -/
def fromWitness (ok : slot.Good Δ) (gt : 3 < slot.arity) (v : Admissible Δ σ w)
    (u : Populated G) {C : Formula (m+1)} (A : Formula m)
    (hit : HistoryRow L Δ w (G.tail 0) (slot.form σ (.ex C)))
    (body : HistoryRow L Δ (.unary .succ w)
      (cons (slot.form (extend σ) C) (G.up.tail 0)) (slot.form (extend σ) A.weaken)) :
    HistoryRow L Δ w (G.tail 0) (slot.form σ A) := by
  have all := slot.universal (L := L) ok v u [] (B := .imp C A.weaken) body.discharge
  let rule := Procedure.small (slot := slot) gt (consequence C A)
  exact HistoryRow.apply (HistoryRow.apply (Row.history (rule.run ok v G) L) all) hit

def trialConsequence (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (bounds : Room D.k slot) (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (B R : Formula m) (x y z : Term m)
    (h : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      ((slot.trialScope D ok v G B x y z).tail 0) (slot.form (extend σ) R.weaken)) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (.imp B (.imp (D.active x y z) R))) := by
  let C := D.missed (rise x) (.var 0)
  let A := Formula.imp B (.imp (D.active x y z) R)
  have row : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      (G.up.tail 0) (slot.form (extend σ) (.imp C A.weaken)) := by
    have e : A.weaken = Formula.imp B.weaken (.imp (D.active (rise x) (rise y) (rise z)) R.weaken) := by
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
