import TimeTravelZF.CertificateScanTableLookupFilter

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

open ScanTable.FixedLookup (noSets directSets passSets restoreLaw fixedSites obligation)

def setFacts (room : Session.SessionRoom D.k slot)
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (B : Formula m) (x y z : Term m) :
    Procedure slot (lastContext D B x y z) (noSets (.var 0)) := by
  have fin := slot.readFinal D room.sets.wide (rise x) (rise y)
    (Ξ := lastContext D B x y z) (.logical (.premise .zero))
  exact directSets room (Session.directUnavailable room gate (rise (rise x)) (rise (rise y)) (.var 0) fin)

def useRow (τ : Slots 2 m) {A B : Formula m}
    (rule : HistoryRow L Δ w g (slot.form τ (.imp A B)))
    (h : HistoryRow L Δ w g (slot.form τ A)) :
    HistoryRow L Δ w g (slot.form τ B) := by
  change HistoryRow L Δ w g (arrow (slot.form τ A) (slot.form τ B)) at rule
  exact HistoryRow.apply rule h

def filteredTrial (room : Session.SessionRoom D.k slot) (space : ScanTable.Space slot)
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) (t : Slot 2) (good : t.Good Δ)
    (req : ScanTable.FixedLookup.Room t) (r b : Program 3)
    (hs : DirectFits slot (registerNode (.var (n := m+2) 0)) (registerContext (.var 0)))
    (ht : DirectFits t (registerNode (.var (n := m+2) 0)) (registerContext (.var 0)))
    (e : Proof Δ (.eq (slot.code D.scanner) (t.code (full r b))))
    (bs : formulaPeak (noSets (.var (n := m+2) 0)) < slot.arity)
    (bt : formulaPeak (noSets (.var (n := m+2) 0)) < t.arity)
    (cap : formulaPeak (restoreLaw fixedSites (.var (n := 1) 0)) < t.arity) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (t.form (extend (extend σ)) (obligation r b (.var 0))) := by
  let u : Term (m+2) := .var 0
  have rule : Procedure t [] (.imp (source (full r b) u) (.imp (noSets u) (obligation r b u))) :=
    .impIntro (.impElim (passSets cap r b u)
      (.impElim (ScanTable.FixedLookup.discharge req r b u) (.logical (.premise .zero))))
  have law := slot.installScan D room space ok v G B x y z t good (full r b) rule hs ht e
  have old := slot.underLast D ok v G B x y z (slot.setFacts D room gate B x y z)
  let τ := extend (extend σ)
  have eq := (slot.staticForm (Δ := Δ) τ (noSets u) bs).symmEq.eqTrans (t.staticForm τ (noSets u) bt)
  exact t.useRow τ (A := noSets u) (B := obligation r b u) law (old.cast eq)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
