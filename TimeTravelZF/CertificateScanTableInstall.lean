import TimeTravelZF.CertificateScanTableLookupFinish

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
set_option maxHeartbeats 300000

open Dynamic
variable (D : Session)

open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate




open Dynamic.Session.BookRead (Room residual excludeAt)

open ScanTable.FixedBook (Requirements reduction reductionProof)

open ScanTable.Bridge (DirectFits source remaining)
open ScanTable.FixedBook (full)

/-- Install a deduction about the last register without interpreting any
of the previous trial assumptions in the new slot. -/
def installScan (room : Session.SessionRoom D.k slot) (space : ScanTable.Space slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) (t : Slot 2) (good : t.Good Δ)
    (p : Program 3) {C : Formula (m+2)}
    (law : Procedure t [] (.imp (source p (.var 0)) C))
    (hs : DirectFits slot (registerNode (.var (n := m+2) 0)) (registerContext (.var 0)))
    (ht : DirectFits t (registerNode (.var (n := m+2) 0)) (registerContext (.var 0)))
    (e : Proof Δ (.eq (slot.code D.scanner) (t.code p))) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (t.form (extend (extend σ)) C) := by
  let H := slot.trialScope D ok v G B x y z
  let Γ := trial D B x y z
  let U := slot.stack ok v.up.up G.up.up (lastContext D B x y z)
  have same : Proof Δ (.eq (U.tail 0)
      (slot.language.stack (extend (extend σ)) (G.up.up.tail 0) (lastContext D B x y z))) := by
    unfold U
    rw [slot.stackEq]
    exact .refl _
  have a := (slot.scannerSource D room space B x y z).run ok v.up.up G.up.up
  have row := Row.history (a.context same.symmEq) (Inaccessible.Induction.language D.k)
  have start := row.cast (ScanTable.Bridge.sourceEq (extend (extend σ)) (.var 0) hs ht e)
  have h := HistoryRow.apply (Row.history (law.run good v.up.up U) _) start
  have shift := (slot.binders ok).shift (m := m+1) (w := .unary .succ w)
    (e := (show slot.language.E (m+1) from extend σ))
    (show (slot.scope ok).Valid (m := m+1) (extend σ) (.unary .succ w) from v.up) G.up Γ
  rw [← slot.stackEq ok v.up G.up Γ] at shift
  have tail := shift.eqTrans (H.shift 0)
  exact h.context (same.eqTrans
    (mapTwo .nodeCode (.refl _) tail))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
