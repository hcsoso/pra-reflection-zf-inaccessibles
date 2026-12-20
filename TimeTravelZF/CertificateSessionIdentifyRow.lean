import TimeTravelZF.CertificateSessionIdentify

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


open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
variable {slot : Slot 2}

def identifyRow (room : LoadRoom D.k slot)
    (bound : Slot.formulaPeak (Session.pairLaw D.k Term.var) < slot.arity)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux table t j : Term m) (src : History.Row m)
    (ready : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ (Restart.available D.k (History.header (startInput D.fuel D.k p)) src labels)))
    (num : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ (D.numerical (Restart.payload p src labels (Travel.pair base aux)) table t j))) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ (D.identified p base (Restart.payload p src labels (Travel.pair base aux)) table
      (D.loop (Restart.payload p src labels (Travel.pair base aux)) t j) src.tape)) := by
  have rule : Procedure slot [] (.imp (Restart.available D.k (History.header (startInput D.fuel D.k p)) src labels) (.imp (D.numerical (Restart.payload p src labels (Travel.pair base aux)) table t j) (D.identified p base (Restart.payload p src labels (Travel.pair base aux)) table
      (D.loop (Restart.payload p src labels (Travel.pair base aux)) t j) src.tape))) := by
    refine (.impIntro (.impIntro ?_))
    exact Session.identify (D := D) (base := base) (aux := aux) (table := table) (t := t) (j := j) room bound
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))
  have r := Template.Row.history (rule.run ok v G) (Inaccessible.Induction.language D.k)
  exact (HistoryRow.apply (HistoryRow.apply r ready) num)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
