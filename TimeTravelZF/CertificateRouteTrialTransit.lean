import TimeTravelZF.CertificateRouteTransitMap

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
open History.Generate



variable {raw adm : Program 1}


def trialMap (p labels base aux y z : Term m) (src : History.Row m) :=
  let x := Restart.payload p src labels (Travel.pair base aux)
  D.transitMap (rise p) (rise x) (rise y) (D.loop (rise x) (rise z) (.var 0))

theorem trialTree (p labels base aux y z : Term m) (src : History.Row m) :
    address (trialMap D p labels base aux y z src 22) = resultAddress D p labels base aux z src :=
  rfl

def trialTransit (wide : 3 < slot.arity)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) :
    let H := slot.resultScope D ok v G p labels base aux y z src
    Row Δ (.unary .succ w) (H.tail 0) (slot.form (extend σ)
      ((Frozen.Transit.before D.k).subst (trialMap D p labels base aux y z src))) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  let t := D.loop (rise x) (rise z) (.var 0)
  let C := resultAt D p labels base aux y z src
  let H := slot.trialScope D ok v G (trialReady D p labels src) x y z
  have r := Session.transitOf (Δ := [C]) (D := D) wide (rise p) (rise base)
    (rise x) (rise y) t (rise src.tape)
    (show Procedure slot [C] C from .logical (.premise .zero))
  exact r.run ok v.up H

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot