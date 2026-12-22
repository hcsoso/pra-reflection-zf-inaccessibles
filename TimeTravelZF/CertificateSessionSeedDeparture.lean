import TimeTravelZF.CertificateSessionSeedMaximum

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


open Session.Final (lateIdle)


def seedWitness (C : Formula (m+1)) : ArithmeticRow [] (.imp (Formula.all C.neg).neg (.ex C)) := by
  refine .impIntro (.impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_)))
  refine .impElim (.logical (.premise (.succ .zero))) (.allIntro (.impIntro ?_))
  have no : ArithmeticRow (C :: [(Formula.ex C).neg,(Formula.all C.neg).neg].map Formula.weaken)
      (Formula.ex C).neg.weaken := .logical (.premise (.succ .zero))
  refine .impElim no (.exIntro (.var 0) ?_)
  change ArithmeticRow _ ((C.rename (Fin.cases 0 (fun i => i.succ.succ))).instantiate (.var 0))
  rw [Formula.open_fresh]
  exact .logical (.premise .zero)

def seedLaw (room : Return.Room D.k slot) (size : Session.SessionRoom D.k slot)
    (p labels base aux y u : Term m) (src : History.Row m) :
    let x := Restart.payload p src labels (Travel.pair base aux)
    Procedure slot [] (.imp (Session.Seed.opened D p src labels base aux y u)
      (.imp (seedGuard D (trialReady D p labels src) x y).neg
        (.ex (freeResult D p labels base aux y src)))) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  let A := trialReady D p labels src
  let N := Session.Final.none D x y
  let O := Session.Seed.opened D p src labels base aux y u
  let C := freeResult D p labels base aux y src
  let B := seedGuard D A x y
  let Γ := [(Formula.all C.neg),B.neg,O]
  have law := slot.replyLaw D room.toLoadRoom size.retention size.pairs p labels base aux y src
  have turn : Procedure slot [] (.imp (.imp A (.imp (.all C.neg) N))
      (.imp (Formula.imp (Formula.all C.neg).neg (.ex C)) (.imp O (.imp B.neg (.ex C))))) := by
    refine .impIntro (.impIntro (.impIntro (.impIntro (.impElim
      (.logical (.premise (.succ (.succ .zero)))) (.impIntro ?_)))))
    have d : Procedure slot (Γ ++ [(Formula.imp (Formula.all C.neg).neg (.ex C)),
        Formula.imp A (.imp (.all C.neg) N)]) O := .logical (.premise (.succ (.succ .zero)))
    have no := Procedure.impElim (A := A) (B := Formula.imp (.all C.neg) N)
      (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))) d.conjLeft
    exact .impElim (.logical (.premise (.succ .zero))) (join room.wide
      (join room.wide d.conjLeft (no.impElim (.logical (.premise .zero))))
      (Session.Seed.offer (D := D) room.wide d))
  exact (turn.impElim law).impElim (.small room.wide (seedWitness C))

def departSeed (room : Return.Room D.k slot) (size : Session.SessionRoom D.k slot)
    (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (p labels base aux y word : Term m) (src : History.Row m)
    (entry : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (Session.Seed.opened D p src labels base aux y word)))
    (step :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let A := trialReady D p labels src
      let H := slot.seedScope D ok v G (seedGuard D A x y) x
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
        (H.tail 0) (slot.form (extend σ) (D.contract (m+1))))
    (start :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let A := trialReady D p labels src
      let H := slot.seedScope D ok v G (seedGuard D A x y) x
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
        (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
          (H.up.tail 0))
        (slot.form (extend (extend σ)) (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg)) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (.ex (freeResult D p labels base aux y src))) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  have no := slot.seedConsequence D room size.reentry compat ok v u
    (trialReady D p labels src) x y step start
  have law := slot.seedLaw D room size p labels base aux y word src
  exact HistoryRow.apply (HistoryRow.apply (Row.history (law.run ok v G) _) entry) no

def ruleOutSeed (room : Return.Room D.k slot) (size : Session.SessionRoom D.k slot)
    (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (p labels base aux y word : Term m) (src : History.Row m)
    (entry : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (Session.Seed.opened D p src labels base aux y word)))
    (step :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let A := trialReady D p labels src
      let H := slot.seedScope D ok v G (seedGuard D A x y) x
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
        (H.tail 0) (slot.form (extend σ) (D.contract (m+1))))
    (start :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let A := trialReady D p labels src
      let H := slot.seedScope D ok v G (seedGuard D A x y) x
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
        (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
          (H.up.tail 0))
        (slot.form (extend (extend σ)) (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg))
    (answer : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      (cons (slot.form (extend σ) (freeResult D p labels base aux y src))
        (G.up.tail 0)) bottom) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) bottom :=
  slot.withWitness ok room.wide v u
    (slot.departSeed D room size compat ok v u p labels base aux y word src entry step start)
    answer

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
