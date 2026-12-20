import TimeTravelZF.CertificatePolicyWitness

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



open TreeScan.Travel
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open Inaccessible.Induction.Transfer.Funded (Model Packed.input Packed.fuel)

def failed (M : Model) (k : Nat) (pol : Program 3) (a i : Term m) :=
  (Inputs.passes (checks k pol) i (Packed.input M k a)).neg

def opened (M : Model) (k : Nat) (p : Term 2) (σ : Slots 2 m) (a : Term m) :=
  let s := controller k p
  s.form (extend σ) (failed M k (marker s.arity) (rise a) (.var 0))

def refuteRun (v : Admissible Δ σ w) (u : Populated G) (M : Model) (k : Nat)
    (p : Term 2) (h : Proof Δ (symbolOk (.numeral 3) p)) (a : Term m)
    (body : HistoryRow (Inaccessible.Induction.language k) Δ (.unary .succ w)
      (cons (opened M k p σ a) (G.up.tail 0)) bottom) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0) bottom := by
  let s := controller k p
  let pol := marker s.arity
  have stop := cutoff v u k p h (.unary (Packed.fuel M k) a) a
  let C : Formula (m+1) := (Inputs.passes (checks k pol) (.var 0) (rise (Packed.input M k a))).neg
  refine s.withWitness (fun _ => h) (controllerRoom k p).wide v u (C := C) stop ?_
  have eq : rise (Packed.input M k a) = Packed.input M k (rise a) := by
    unfold Packed.input
    rw [Restart.Cutoff.rootRise]
    simp only [rise,Term.rename_unary]
  unfold C
  rw [eq]
  exact body

def openedOk (v : Admissible Δ σ w) (M : Model) (k : Nat)
    (p : Term 2) (h : Proof Δ (symbolOk (.numeral 3) p)) (a : Term m) :
    Proof Δ (well (.unary .succ w) (opened M k p σ a)) :=
  (controller k p).formulaOk (fun _ => h) v.up (failed M k (marker (controller k p).arity) (rise a) (.var 0))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
