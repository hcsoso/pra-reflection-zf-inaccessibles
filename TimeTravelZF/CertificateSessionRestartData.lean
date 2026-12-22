import TimeTravelZF.CertificateSessionCommandProof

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


open Inaccessible.Induction (language)

/-- The register, the excluded direct rules and the original availability
    are retained together, without the numerical trial hypotheses. -/
def restartData (A : Formula m) (x y : Term m) :=
  let a := rise (rise x)
  let b := rise (rise y)
  Formula.conj (finalRegister D a b (.var 0))
    (.conj (D.unavailable (.var 0)) (.conj (D.missed a (.var 1)) A.weaken.weaken))

def readRestart (room : Session.SessionRoom D.k slot)
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (p labels : Term m) (src : History.Row m) (x y z : Term m) :
    Procedure slot (lastContext D (shield D p labels src x y) x y z)
      (restartData D (trialReady D p labels src) x y) := by
  let B := shield D p labels src x y
  let Γ := lastContext D B x y z
  have gt := room.sets.wide
  have last := slot.readFinal D gt (rise x) (rise y)
    (Ξ := Γ) (.logical (.premise .zero))
  have saved : Procedure slot Γ B.weaken.weaken := .logical (.premise (.succ (.succ .zero)))
  refine join gt last (join gt (Session.directUnavailable room gate
    (rise (rise x)) (rise (rise y)) (.var 0) last) (join gt ?_ ?_))
  · rw [← weakenMiss]
    exact .logical (.premise (.succ (.succ (.succ .zero))))
  · exact saved.conjLeft

def assembleRestart (room : Session.SessionRoom D.k slot)
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m)
    (step : Session.CommandProof.checked D slot (m+1))
    (start :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let A := trialReady D p labels src
      let H := slot.trialScope D ok v G (shield D p labels src x y) x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
        (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
          (H.up.tail 0))
        (slot.form (extend (extend σ))
          (.imp (restartData D A x y)
            (Session.Final.idle D (rise (rise x)) (rise (rise y)) (.var 0)).neg))) :
    RestartCases slot D ok v G p labels base aux y z src := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  let B := shield D p labels src x y
  let H := slot.trialScope D ok v G B x y z
  exact ⟨Row.history ((Session.CommandProof.close step).run ok v.up H) _,
    HistoryRow.apply start (slot.underLast D ok v G B x y z
      (slot.readRestart D room gate p labels src x y z))⟩

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot