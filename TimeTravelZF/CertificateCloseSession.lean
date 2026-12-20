import TimeTravelZF.CertificateSessionMaximum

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


def closeSession (room : Return.Room D.k slot) (bounds : Room D.k slot)
    (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (step : Session.Step slot D)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (x t z : Term m) (R : Formula (m+1+1))
    (seed : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      (cons (slot.form (extend σ) (D.missed (rise x) (.var 0))) (G.up.tail 0))
      (slot.form (extend σ) (D.active (rise x) (rise t) (rise z))))
    (depart : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      (cons (slot.form (extend σ) (D.numerical (rise x) (rise t) (rise z) (.var 0)))
        (cons (slot.form (extend σ) (D.missed (rise x) (.var 0))) (G.up.tail 0))) bottom)
    (back : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      (cons (slot.form (extend σ) (D.returning (rise x) (rise t) (rise z) (.var 0)))
        (cons (slot.form (extend σ) (D.missed (rise x) (.var 0))) (G.up.tail 0)))
      (slot.form (extend σ) (Register.above (registered D (rise x) R) .zero)))
    (body : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (registered D (rise x) R)))
        ((G.up.push (slot.formulaOk ok v.up (D.missed (rise x) (.var 0)))).up.tail 0)) bottom) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) bottom := by
  let F := D.missed (rise x) (.var 0)
  have valid := slot.formulaOk ok v.up F
  let H := G.up.push valid
  have pop : Populated H := Template.Standard.populated G.up valid
  have miss : Row Δ (.unary .succ w) (H.tail 0) (slot.form (extend σ) F) :=
    ⟨_,Assembly.premise (G.up.valid 0) valid⟩
  have returning := returningRow room step ok v.up H (rise x) (rise t) (rise z) (.var 0)
    seed (miss.history _) depart.discharge
  have start := HistoryRow.apply back.discharge returning
  have maximal := HistoryRow.apply
    (slot.sessionMaximum D ok v.up pop bounds compat (rise x) R) start
  exact slot.withWitness ok bounds.wide v u (slot.sessionStop D ok v u bounds compat x)
    (slot.withWitness ok bounds.wide v.up pop maximal body)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
