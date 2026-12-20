import TimeTravelZF.CertificateParameterCutoff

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

def chosen (L : Language) (p : Term 2) : Slot 2 :=
  ⟨max 4 (freshFor L),fun _ => p,fun _ => .zero⟩

theorem chosenFits (L : Language) (p : Term 2) : (chosen L p).Compatible L := by
  simp only [Compatible,chosen,freshFor]
  omega

def policyCutoff (v : Admissible Δ σ w) (u : Populated G) (k : Nat)
    (p : Term 2) (h : Proof Δ (symbolOk (.numeral 3) p)) (c a : Term m)
    (path : Restart.Cutoff.Guarded.PathLaw k
      (marker (chosen (Inaccessible.Induction.language k) p).arity)) :
    let s := chosen (Inaccessible.Induction.language k) p
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (s.form σ (Restart.Cutoff.failure k (marker s.arity) (Launch.root k c a))) := by
  let s := chosen (Inaccessible.Induction.language k) p
  have gt : 3 < s.arity := Nat.lt_of_lt_of_le (by decide : 3 < 4) (Nat.le_max_left _ _)
  let q := Restart.Cutoff.Guarded.missed (Δ := []) k (marker s.arity) c a path
  exact s.transferTI (fun _ => h) (chosenFits _ _) v u q.raw (q.valid s.arity gt)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
