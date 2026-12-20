import TimeTravelZF.CertificatePolicyBlocked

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


def capacity (k : Nat) :=
  max (max 4 (freshFor (Inaccessible.Induction.language k)))
    (max (formulaPeak (startSchema k) + 1) (formulaPeak (advanceSchema k) + 1))

def controller (k : Nat) (p : Term 2) : Slot 2 := ⟨capacity k,fun _ => p,fun _ => .zero⟩

theorem controllerFits (k : Nat) (p : Term 2) : (controller k p).Compatible (Inaccessible.Induction.language k) := by
  simp only [Compatible,controller,capacity,freshFor]
  omega

theorem controllerRoom (k : Nat) (p : Term 2) : Room k (controller k p) := by
  constructor <;> simp only [controller,capacity] <;> omega

def cutoff (v : Admissible Δ σ w) (u : Populated G) (k : Nat)
    (p : Term 2) (h : Proof Δ (symbolOk (.numeral 3) p)) (c a : Term m) :
    let s := controller k p
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (s.form σ (Restart.Cutoff.failure k (marker s.arity) (Launch.root k c a))) := by
  let s := controller k p
  let pol := marker s.arity
  let q := block k pol (Launch.amount c) (Launch.root k c a)
  have stop := s.transferTI (fun _ => h) (controllerFits k p) v u q.raw (q.valid _ (controllerRoom k p).wide)
  let pass := unbounded (Δ := []) (controllerRoom k p) pol c a
  exact HistoryRow.apply stop (Row.history (pass.run (fun _ => h) v G) _)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
