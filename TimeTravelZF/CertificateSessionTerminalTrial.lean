import TimeTravelZF.CertificateSessionTerminal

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



theorem weakenMiss (x : Term m) :
    (D.missed (rise x) (.var 0)).weaken = D.missed (rise (rise x)) (.var 1) := by
  unfold Session.missed
  simp only [Formula.weaken,Formula.neg,Formula.rename,Inputs.passes,Inputs.bad,
    Term.rename_binary,Term.rename_zero,Term.rename]
  have e := risePacked D (rise x)
  unfold rise at e ⊢
  rw [e]
  rfl

def lastContext (B : Formula m) (x y z : Term m) :=
  Register.last (occurrences D (rise x) (rise y)) :: (trial D B x y z).map Formula.weaken

def underLast (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) {C : Formula (m+2)}
    (law : Procedure slot (lastContext D B x y z) C) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0)) (slot.form (extend (extend σ)) C) := by
  let H := slot.trialScope D ok v G B x y z
  let Γ := trial D B x y z
  have e := (slot.binders ok).shift (m := m+1) (w := .unary .succ w)
    (e := (show slot.language.E (m+1) from extend σ))
    (show (slot.scope ok).Valid (m := m+1) (extend σ) (.unary .succ w) from v.up) G.up Γ
  rw [← slot.stackEq ok v.up G.up Γ] at e
  have tail := e.eqTrans (H.shift 0)
  exact (Row.history (law.run ok v.up.up G.up.up) _).context
    (mapTwo .nodeCode (.refl _) tail)

def terminalTrial (room : SeedRoom D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (slot.form (extend (extend σ))
        (.conj (terminal D (rise (rise x)) (rise (rise y)) (.var 0))
          (.conj (D.missed (rise (rise x)) (.var 1)) B.weaken.weaken))) := by
  refine slot.underLast D ok v G B x y z (join room.wide
    (slot.inspectFinal D room (rise x) (rise y) (.logical (.premise .zero))) (join room.wide ?_ ?_))
  · rw [← weakenMiss]
    exact .logical (.premise (.succ (.succ (.succ .zero))))
  · exact .logical (.premise (.succ (.succ .zero)))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
