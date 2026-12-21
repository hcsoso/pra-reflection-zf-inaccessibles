import TimeTravelZF.CertificateSessionNumberFacts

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

def resultScope (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) :=
  let x := Restart.payload p src labels (Travel.pair base aux)
  let H := slot.trialScope D ok v G (trialReady D p labels src) x y z
  H.push (slot.formulaOk ok v.up (resultAt D p labels base aux y z src))

def resultAddress (p labels base aux z : Term m) (src : History.Row m) :=
  let x := Restart.payload p src labels (Travel.pair base aux)
  Frozen.callAddress (D.loop (rise x) (rise z) (.var 0))

def resultTrace (room : SeedRoom D.k slot)
    (site : D.site = Mode.Screen.site D.k raw adm)
    (testEq : D.test = Mode.Screen.ordinary D.k raw)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) :
    let H := slot.resultScope D ok v G p labels base aux y z src
    let c := resultAddress D p labels base aux z src
    Row Δ (.unary .succ w) (H.tail 0)
      (slot.form (extend σ) (Session.numberFacts raw adm D.k (rise base) c)) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  let t := D.loop (rise x) (rise z) (.var 0)
  let C := resultAt D p labels base aux y z src
  let H := slot.trialScope D ok v G (trialReady D p labels src) x y z
  have r := Session.numberFactsOf (Δ := [C]) (D := D) room site testEq
    (rise p) (rise base) (rise x) (rise y) t (rise src.tape)
    (show Procedure slot [C] _ from (show Procedure slot [C] C from .logical (.premise .zero)).conjLeft)
  exact r.run ok v.up H

def resultAccess (room : SeedRoom D.k slot)
    (site : D.site = Mode.Screen.site D.k raw adm)
    (testEq : D.test = Mode.Screen.ordinary D.k raw)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) :
    let H := slot.resultScope D ok v G p labels base aux y z src
    let c := resultAddress D p labels base aux z src
    Row Δ (.unary .succ w) (H.tail 0) (slot.form (extend σ) (Travel.mem (rise base) c)) ×
      Row Δ (.unary .succ w) (H.tail 0)
        (slot.form (extend σ) (prior (Mode.Screen.ordinary D.k raw) c).neg) := by
  let H := slot.resultScope D ok v G p labels base aux y z src
  let c := resultAddress D p labels base aux z src
  let B := (prior (Mode.Screen.ordinary D.k raw) c).neg
  let F := Session.numberFacts raw adm D.k (rise base) c
  have r := slot.resultTrace D room site testEq ok v G p labels base aux y z src
  have law : Procedure slot [F] B := .conjLeft (.conjRight (.logical (.premise .zero)))
  have l := (Procedure.impIntro law).run ok v.up H
  exact ⟨r.left (H.valid 0) (slot.formulaOk ok v.up (Travel.mem (rise base) c)),
    ⟨_, applyRow (H.valid 0) (slot.formulaOk ok v.up B) l.check r.check⟩⟩

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot