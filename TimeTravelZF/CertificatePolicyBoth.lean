import TimeTravelZF.CertificatePolicyFrozen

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



open Inaccessible.Induction.Countdown renaming lifted → upR

def bothRule (C D : Formula (m+1)) : ArithmeticRow []
    (.imp (.all (.imp C (.all (upR D).neg))) (.imp (.ex C) (.imp (.ex D) .falsum))) := by
  let F := Formula.imp C (.all (upR D).neg)
  let Γ := [Formula.ex D,Formula.ex C,Formula.all F]
  refine .impIntro (.impIntro (.impIntro (.exElim (.logical (.premise (.succ .zero))) ?_)))
  have d : ArithmeticRow (C :: Γ.map Formula.weaken) (Formula.all F).weaken :=
    .logical (.premise (.succ (.succ (.succ .zero))))
  have e := ArithmeticRow.allElim (.var 0) d
  change ArithmeticRow _ ((F.rename (Fin.cases 0 (fun i => i.succ.succ))).instantiate (.var 0)) at e
  rw [Formula.open_fresh] at e
  have q := e.impElim (.logical (.premise .zero))
  have r : ArithmeticRow (C :: Γ.map Formula.weaken)
      (.imp (.all (upR D).neg) (.imp (.ex (upR D)) .falsum)) :=
    .under _ (.under _ (.under _ (.under _ (useWitness (upR D)))))
  exact .impElim (.impElim r q) (.logical (.premise (.succ .zero)))

def withBoth (ok : slot.Good Δ) (gt : 3 < slot.arity) (v : Admissible Δ σ w)
    (u : Populated G) {C D : Formula (m+1)}
    (first : HistoryRow L Δ w (G.tail 0) (slot.form σ (.ex C)))
    (second : HistoryRow L Δ w (G.tail 0) (slot.form σ (.ex D)))
    (body : HistoryRow L Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (upR D))
        (cons (slot.form (extend (extend σ)) C.weaken) (G.up.up.tail 0))) bottom) :
    HistoryRow L Δ w (G.tail 0) bottom := by
  have inner := slot.universal (L := L) ok v.up u.up [C] (B := (upR D).neg) body.discharge
  have all := slot.universal (L := L) ok v u [] (B := .imp C (.all (upR D).neg)) inner.discharge
  let rule := Procedure.small (slot := slot) gt (bothRule C D)
  have h := HistoryRow.apply (Row.history (rule.run ok v G) L) all
  exact HistoryRow.apply (HistoryRow.apply h first) second

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
