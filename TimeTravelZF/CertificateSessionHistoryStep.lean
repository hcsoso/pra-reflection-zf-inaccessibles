import TimeTravelZF.CertificateSessionHistoryDispatch
import TimeTravelZF.CertificateSessionRestartData
import TimeTravelZF.CertificateSessionModeCapacity

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Admissible)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic
open Session.CommandProof (minimumLaw)
open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
variable {m : Nat} {Δ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m}
variable (slot : Slot 2) (D : Session)
set_option maxHeartbeats 4000000

/-- The separately supplied minimum row must be checked at the actual
    slot environment and trial context. No new controller premise is kept. -/
def historyStep {cmd : Program 2}
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (fixed : Procedure slot [] (.imp (minimumLaw D cmd m) (D.contract m)))
    (minimum : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (minimumLaw D cmd m))) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (D.contract m)) :=
  HistoryRow.apply (Template.Row.history (fixed.run ok v G) _) minimum

def assembleHistory (room : Session.SessionRoom D.k slot)
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m)
    {cmd : Program 2}
    (fixed : Procedure slot [] (.imp (minimumLaw D cmd (m+1)) (D.contract (m+1))))
    (minimum :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let H := slot.trialScope D ok v G (shield D p labels src x y) x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w) (H.tail 0)
        (slot.form (extend σ) (minimumLaw D cmd (m+1))))
    (start :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let A := trialReady D p labels src
      let H := slot.trialScope D ok v G (shield D p labels src x y) x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
        (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
          (H.up.tail 0))
        (slot.form (extend (extend σ))
          (.imp (restartData D A x y)
            (Session.Final.idle D (rise (rise x)) (rise (rise y)) (.var 0)).neg))) :
    RestartCases slot D ok v G p labels base aux y z src := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  let B := shield D p labels src x y
  let H := slot.trialScope D ok v G B x y z
  exact ⟨slot.historyStep D ok v.up H fixed minimum,
    HistoryRow.apply start (slot.underLast D ok v G B x y z
      (slot.readRestart D room gate p labels src x y z))⟩

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot

namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 4000000

open Template (HistoryRow Row pairMove)
open FamilyCode (presence inner)
open Walk (Action)
open Inaccessible.Induction (language)
open TreeScan.Travel (mem)


open Template.Standard (skip)
open Pattern (extend)
open PRA.Specialize
open Inaccessible.Induction (Stored.valid Stored.wkValid)
variable {g : Term 2}

variable (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)




open Dynamic.Session.CommandProof (Actions FixedBranches route minimumLaw)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit

open Admission.Verify.Issue.Journal.Return.Blueprint (selected channels)

def historyModeProof (r : Actions)
    (branches :
      let Q := modePorts k P
      let s := selected k z Q
      let c := channels k Q
      let D := s.screenedService k c rest fallback (route r)
      FixedBranches (s.frame k c) D r (.var (n := 33) 2) (.var 1) (.var 0)) :
    let Q := modePorts k P
    let s := selected k z Q
    let c := channels k Q
    let D := s.screenedService k c rest fallback (route r)
    Procedure (s.frame k c) [] (.imp (minimumLaw D r.minimum 30) (D.contract 30)) := by
  let Q := modePorts k P
  let s := selected k z Q
  let c := channels k Q
  let D := s.screenedService k c rest fallback (route r)
  have gt := (s.sessionRoom k (reserveScreen (receiverPorts k (responsePorts k Q)) k)).sets.wide
  exact Dynamic.Session.CommandProof.conditional (D := D) (raw := s.rawAt k c)
    gt (z.modeRoom k P) rfl rfl branches

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
