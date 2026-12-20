import TimeTravelZF.CertificateSessionTripFrame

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


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)

variable {Γ : List (Formula m)}

def afterTravel (a t j data : Term m) :=
  Travel.pair (.unary .succ (clock (D.loop a t j))) data

theorem atWord (a u : Term m) (R : Formula (m+1)) :
    (Register.witness (registered D a R) .zero).instantiate u =
      Formula.conj
        (.conj (Inputs.passes (prefixTest D.k D.policy) (fst u) (Dynamic.packed D.fuel D.k a))
          (R.instantiate u))
        (Internal.lower (fst u) .zero) := by
  simp only [Formula.instantiate, Register.witness,registered,Formula.subst,
    Inputs.passes,Inputs.bad,Internal.lower,Travel.fst,Term.subst_unary,Term.subst_binary,
    Term.subst_zero,Dynamic.packedSub,dropRise,Term.subst,Fin.cases_zero]

def offerTravel (room : Session.TripRoom D.k slot)
    (a table t j data : Term m) (R : Formula (m+1))
    (row : Procedure slot Γ (D.restoredAt a table t j))
    (body : Procedure slot Γ (R.instantiate (afterTravel D a t j data))) :
    Procedure slot Γ (Register.above (registered D a R) .zero) := by
  let i := Term.unary .succ (clock (D.loop a t j))
  let u := afterTravel D a t j data
  let p := Dynamic.packed D.fuel D.k a
  have gt := room.wide
  have e : Procedure slot Γ (.eq (fst u) i) :=
    Procedure.first room.fields (.small gt (.refl (Travel.pair i data)))
  have passed := row.conjLeft.conjRight.conjLeft.conjLeft
  let P := Inputs.passes (prefixTest D.k D.policy) (.var 0) (rise p)
  have sub (s : Term m) : P.instantiate s = Inputs.passes (prefixTest D.k D.policy) s p := by
    simp only [P,Formula.instantiate,Inputs.passes,Inputs.bad,Formula.subst,Term.subst_binary,
      Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
  have havePass : Procedure slot Γ (P.instantiate i) := by rw [sub]; exact passed
  have hit := Procedure.changeAt gt P (.symm gt e) havePass
  rw [sub] at hit
  refine .introduce gt u ?_
  rw [atWord]
  exact join gt (join gt hit body) (slot.floor gt _)

def offerRestored (room : Session.TripRoom D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (x y z j data : Term m) (R : Formula (m+1))
    (row : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ (D.restoredAt x y z j)))
    (body : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ (R.instantiate (afterTravel D x z j data)))) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ (Register.above (registered D x R) .zero)) := by
  have rule : Procedure slot [] (.imp (D.restoredAt x y z j) (.imp (R.instantiate (afterTravel D x z j data)) (Register.above (registered D x R) .zero))) := by
    refine (.impIntro (.impIntro ?_))
    exact slot.offerTravel D room x y z j data R
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))
  have r := Template.Row.history (rule.run ok v G) (Inaccessible.Induction.language D.k)
  exact (HistoryRow.apply (HistoryRow.apply r row) body)

def reenterAt (room : Session.TripRoom D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) (data : Term (m+1)) (R : Formula (m+2))
    (body :
      let H := slot.trialScope D ok v G B x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
        (cons (slot.form (extend σ) (D.returning (rise x) (rise y) (rise z) (.var 0))) (H.tail 0))
        (slot.form (extend σ) (R.instantiate (afterTravel D (rise x) (rise z) (.var 0) data)))) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      (cons (slot.form (extend σ) (D.returning (rise x) (rise y) (rise z) (.var 0))) (H.tail 0))
      (slot.form (extend σ) (Register.above (registered D (rise x) R) .zero)) := by
  let H := slot.trialScope D ok v G B x y z
  let A := D.returning (rise x) (rise y) (rise z) (.var 0)
  let C := R.instantiate (afterTravel D (rise x) (rise z) (.var 0) data)
  have rule : Procedure slot [A] (.imp C (Register.above (registered D (rise x) R) .zero)) := by
    refine .impIntro (slot.offerTravel D room (rise x) (rise y) (rise z) (.var 0) data R ?_
      (.logical (.premise .zero)))
    exact Session.restoreAt (D := D) (a := rise x) (table := rise y) (t := rise z) (j := .var 0)
      room (.logical (.premise (.succ .zero)))
  exact HistoryRow.apply (Row.history (rule.run ok v.up H) _) body

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
