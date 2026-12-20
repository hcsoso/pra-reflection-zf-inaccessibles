import TimeTravelZF.CertificatePolicyCutoff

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



def useWitness (C : Formula (m+1)) : ArithmeticRow []
    (.imp (.all (.imp C .falsum)) (.imp (.ex C) .falsum)) := by
  let F := Formula.imp C .falsum
  refine .impIntro (.impIntro (.exElim (.logical (.premise .zero)) ?_))
  have d : ArithmeticRow (C :: [Formula.ex C, Formula.all F].map Formula.weaken)
      (Formula.all F).weaken := .logical (.premise (.succ (.succ .zero)))
  have e := ArithmeticRow.allElim (.var 0) d
  change ArithmeticRow _ ((F.rename (Fin.cases 0 (fun i => i.succ.succ))).instantiate (.var 0)) at e
  rw [Formula.open_fresh] at e
  exact .impElim e (.logical (.premise .zero))

def withWitness (ok : slot.Good Δ) (gt : 3 < slot.arity) (v : Admissible Δ σ w)
    (u : Populated G) {C : Formula (m+1)}
    (hit : HistoryRow L Δ w (G.tail 0) (slot.form σ (.ex C)))
    (body : HistoryRow L Δ (.unary .succ w)
      (cons (slot.form (extend σ) C) (G.up.tail 0)) bottom) :
    HistoryRow L Δ w (G.tail 0) bottom := by
  have all := slot.universal (L := L) ok v u [] (B := .imp C .falsum) body.discharge
  let rule := Procedure.small (slot := slot) gt (useWitness C)
  exact HistoryRow.apply (HistoryRow.apply (Row.history (rule.run ok v G) L) all) hit

def formulaOk (ok : slot.Good Δ) (v : Admissible Δ σ w) (C : Formula m) :
    Proof Δ (well w (slot.form σ C)) :=
  (slot.scope ok).syntaxOk (m := m) (e := (show slot.language.E m from σ)) (w := w)
    (show (slot.scope ok).Valid (m := m) σ w from v) C

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
