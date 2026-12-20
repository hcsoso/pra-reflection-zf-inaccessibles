import TimeTravelZF.CertificatePolicyAdvance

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



def bounded (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G) {k : Nat}
    (room : Room k slot) (compat : slot.Compatible (Inaccessible.Induction.language k))
    (pol : Program 3) (c a : Term m) (A : Formula (m+1)) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      (slot.form σ (.imp (A.instantiate .zero) (keep k pol c a A).neg)) := by
  let D := march k pol (Launch.amount c) (Launch.root k c a) A
  let S := A.instantiate .zero
  let E := keep k pol c a A
  let q := exclude (Δ := []) k pol (Launch.amount c) (Launch.root k c a) A
  have r := slot.transferTI ok compat v u q.raw (q.valid _ room.wide)
  have t := (toMarch (Δ := []) room pol c a A).run ok v G
  have cut : ArithmeticRow [] (.imp (.imp S D.neg) (.imp (.imp E D) (.imp S E.neg))) :=
    .impIntro (.impIntro (.impIntro (.impIntro
      (.impElim (.impElim (.logical (.premise (.succ (.succ (.succ .zero)))))
        (.logical (.premise (.succ .zero))))
        (.impElim (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero)))))))
  have q₀ := (Procedure.small room.wide cut).run ok v G
  exact HistoryRow.apply (HistoryRow.apply (Row.history q₀ _) r) (Row.history t _)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
