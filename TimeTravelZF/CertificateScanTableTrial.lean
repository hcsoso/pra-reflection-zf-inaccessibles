import TimeTravelZF.CertificateSessionPruneTrial
import TimeTravelZF.CertificateScanTableOpen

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

structure ScanRoom (s : Slot 2) : Prop where
  books : Room s
  scan : ScanTable.Space s

def scannerTrial (room : Session.SessionRoom D.k slot) (space : ScanRoom slot)
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) (f l : Term (m+2)) :
    let H := slot.trialScope D ok v G B x y z
    let u : Term (m+2) := .var 0
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (slot.form (extend (extend σ))
        (.conj (TreeScan.enabled D.scanner D.scanner (registerNode u) (registerContext u))
          (residual D.scanner (registerNode u) (registerContext u) f l))) := by
  have gt := room.sets.wide
  apply slot.underLast D ok v G B x y z
  have fin := slot.readFinal D gt (rise x) (rise y)
    (Ξ := lastContext D B x y z) (.logical (.premise .zero))
  have site := fin.conjLeft.conjRight.conjRight.conjLeft
  have proved := site.conjRight.conjRight.conjRight.conjRight.conjRight.conjRight
  exact join gt (ScanTable.root space.scan proved) (excludeAt space.books f l
    (Session.directUnavailable room gate (rise (rise x)) (rise (rise y)) (.var 0) fin))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
