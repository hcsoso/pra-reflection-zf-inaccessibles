import TimeTravelZF.CertificateSessionSeedOpen
import TimeTravelZF.CertificateSessionHistoryStartTrial
import TimeTravelZF.CertificateSessionFinalTrial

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

def seedTrial (B : Formula m) (x : Term m) :=
  [B.weaken, D.missed (rise x) (.var 0)]

def seedScope (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x : Term m) :=
  slot.stack ok v.up G.up (seedTrial D B x)

def seedPopulated (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x : Term m) :
    Populated (slot.seedScope D ok v G B x) :=
  Template.Standard.populated _ _

def underSeed (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x : Term m) {C : Formula (m+1)}
    (h : Procedure slot (seedTrial D B x) C) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      ((slot.seedScope D ok v G B x).tail 0) (slot.form (extend σ) C) := by
  unfold seedScope
  rw [slot.stackEq]
  exact Row.history (h.run ok v.up G.up) _

def seedEnd (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (bounds : Room D.k slot) (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (B : Formula m) (x : Term m)
    (h : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      ((slot.seedScope D ok v G B x).tail 0) bottom) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ B.neg) := by
  let C := D.missed (rise x) (.var 0)
  let A := Formula.neg B
  have row : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      (G.up.tail 0) (slot.form (extend σ) (.imp C A.weaken)) := by
    unfold seedScope at h
    rw [slot.stackEq] at h
    exact h.discharge.discharge
  have all := slot.universal (L := Inaccessible.Induction.language D.k) ok v u []
    (B := .imp C A.weaken) row
  let rule := Procedure.small (slot := slot) bounds.wide (consequence C A)
  exact HistoryRow.apply (HistoryRow.apply (Row.history (rule.run ok v G) _) all)
    (slot.sessionStop D ok v u bounds compat x)

def seedLast (B : Formula m) (x y : Term m) :=
  Register.last (occurrences D (rise x) (rise y)) :: (seedTrial D B x).map Formula.weaken

def underSeedLast (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y : Term m) {C : Formula (m+2)}
    (law : Procedure slot (seedLast D B x y) C) :
    let H := slot.seedScope D ok v G B x
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0)) (slot.form (extend (extend σ)) C) := by
  let H := slot.seedScope D ok v G B x
  let Γ := seedTrial D B x
  have e := (slot.binders ok).shift (m := m+1) (w := .unary .succ w)
    (e := (show slot.language.E (m+1) from extend σ))
    (show (slot.scope ok).Valid (m := m+1) (extend σ) (.unary .succ w) from v.up) G.up Γ
  rw [← slot.stackEq ok v.up G.up Γ] at e
  have tail := e.eqTrans (H.shift 0)
  exact (Row.history (law.run ok v.up.up G.up.up) _).context
    (mapTwo .nodeCode (.refl _) tail)

def seedGuard (A : Formula m) (x y : Term m) :=
  Formula.conj (.conj A (Session.Final.none D x y)) (Register.above (occurrences D x y) .zero)

def seedLateProof (room : Return.Room D.k slot) (size : Session.SessionRoom D.k slot)
    (p labels base aux y : Term m) (src : History.Row m) (t : Term (m+2)) :
    let x := Restart.payload p src labels (Travel.pair base aux)
    let B := seedGuard D (trialReady D p labels src) x y
    Procedure slot (seedLast D B x y) (lateResult D p labels base aux y src t) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  let B := seedGuard D (trialReady D p labels src) x y
  let Γ := seedLast D B x y
  have body : Procedure slot Γ B.weaken.weaken := .logical (.premise (.succ .zero))
  have ready : Procedure slot Γ (trialReady D p labels src).weaken.weaken := body.conjLeft.conjLeft
  unfold trialReady at ready
  rw [Session.liftStart,Session.liftStart] at ready
  have last := slot.readFinal D room.wide (rise x) (rise y) (Ξ := Γ) (.logical (.premise .zero))
  have miss : Procedure slot Γ (D.missed (rise (rise x)) (.var 1)) := by
    rw [← weakenMiss]
    exact .logical (.premise (.succ (.succ .zero)))
  have step := Session.Final.certifyStart (D := D) room size (rise (rise p)) (rise (rise labels))
    (rise (rise base)) (rise (rise aux)) (rise (rise y)) (.var 0) t (.var 1)
    (liftRow (liftRow src)) ready
  have turn : Procedure slot Γ (.imp (D.contract (m+2))
      (.imp (finalRegister D (rise (rise x)) (rise (rise y)) (.var 0))
        (.imp (D.missed (rise (rise x)) (.var 1)) (.imp (.eq (clock t) (fst (.var 0)))
          (.imp (D.active (rise (rise x)) (rise (rise y)) t)
            (D.certified (rise (rise p)) (rise (rise base)) (rise (rise x)) (rise (rise y))
              (D.loop (rise (rise x)) t (.var 1)) (rise (rise src.tape)))))))) := by
    simp only [x,liftInput]
    exact step
  refine .impElim (.impElim (.impElim (.impIntro (.impIntro (.impIntro (.impIntro ?_)))) turn) last) miss
  exact .impElim (.impElim (.impElim (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise .zero))) (.logical (.premise (.succ (.succ .zero)))))
    (.logical (.premise (.succ .zero)))

def seedLateTrial (room : Return.Room D.k slot) (size : Session.SessionRoom D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y : Term m) (src : History.Row m) (t : Term (m+2)) :
    let x := Restart.payload p src labels (Travel.pair base aux)
    let B := seedGuard D (trialReady D p labels src) x y
    let H := slot.seedScope D ok v G B x
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (slot.form (extend (extend σ)) (lateResult D p labels base aux y src t)) :=
  slot.underSeedLast D ok v G _ _ y (slot.seedLateProof D room size p labels base aux y src t)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
