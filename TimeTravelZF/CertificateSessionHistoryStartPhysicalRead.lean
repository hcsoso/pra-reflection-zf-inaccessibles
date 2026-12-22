import TimeTravelZF.CertificateSessionHistoryStartCompose

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports)
open Template (HistoryRow)
open FamilyCode (inner)
open Inaccessible.Induction (language)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Dynamic.Session.CommandProof (Actions FixedBranches route)
variable (z : Fields) (k : Nat) (P : Ports) (rest fallback : Program 3) (orig : Term 29)
set_option maxHeartbeats 350000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued



open Pattern (extend)
open Dynamic.Session.CommandProof (minimumLaw)
open Slot.Launch (combined symbols)
variable (scan code : Term 2)
set_option pp.maxSteps 150

open Pattern (eval)
open Stopping (two)
open Inaccessible.Induction.Transfer
open Inaccessible.Induction.Transfer.Funded (Model)
open LaunchLog (frameAt baseAt stackAt initial reads)
open Slot.Launch.Instance (condition)
variable {l : Nat} {A : Signed.Formula}

namespace Reader


open Dynamic.Session
open Dynamic.Session.PhysicalLaunch (PackRoom)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open ScanTable.FixedLookup.NumberGate (off)
open ScanTable.FixedLookup.NumberGate.LiteralPass (tableKey)
open Pattern.Standard (sat sound add)

def currentFrame :=
  frameAt (fields z k P) k (frame k P) (LaunchLog.initial (Slot.Launch.symbols scan))

def lower (room : PackRoom (currentFrame z k P scan)) (p : Program 2) (f r : Program 3) :=
  let D := session z k P rest fallback
  Procedure (currentFrame z k P scan) (assumptions z k P rest fallback orig)
    (PhysicalLaunch.condition room D (rise (rise (launchInput orig))) (.var 0) p f r)

variable {p : Program 2} {f r : Program 3}

def lowerCode (room : PackRoom (currentFrame z k P scan))
    (lt : Slot.formulaPeak Procedure.fieldSchema < (currentFrame z k P scan).arity)
    (law : lower z k P rest fallback orig scan room p f r) :=
  PhysicalLaunch.compose room (session z k P rest fallback)
    (rise (rise (launchInput orig))) (.var 0) p (language k) (f := f) (r := r)
    (Δ := assumptions z k P rest fallback orig)
    law lt (good z k P scan) (valid z k P)
    (baseAt (fields z k P) k (frame k P) (LaunchLog.initial (Slot.Launch.symbols scan)))

variable (M : Model) (init : Program 1) (policy : Program 3) (bound : A.arity ≤ l)

theorem sameMenu (S : Slot 2) (wide : 3 < S.arity) (τ : Pattern.Slots 2 (29+2))
    (key : Pattern.eval (Stopping.two l A.code) (S.code (Menu.gate p)) =
      program (Menu.gate (tableKey M k init policy A bound))) :
    Pattern.eval (Stopping.two l A.code) (S.form τ (off p (.var 0))) =
      Pattern.eval (Stopping.two l A.code) (condition 29 M k init policy A bound τ) := by
  let t := Slot.Launch.Instance.fixedReader 29 M k init policy A bound
  let q := Menu.gate (tableKey M k init policy A bound)
  let ρ := Stopping.two l A.code
  let X := Formula.eq (S.code (Menu.gate p)) (t.code q)
  have fits := Slot.Launch.Instance.fits 29 M k init policy A bound
  have eq : Pattern.eval ρ (t.code q) = program q := by
    have fixed := Pattern.Standard.closed (t.unaffected q fits.menu) ρ
    rw [← fixed, Pattern.numeralEval]
  have h : sat ρ [X] := add (fun _ h => nomatch h) (key.trans eq.symm)
  have row := S.sameGate (Δ := [X]) t wide fits.dynamic.lookup.book.room.scan.wide τ
    (f := Menu.gate p) (g := q) (.logical (.premise .zero))
  exact sound row ρ h

theorem menuAccepted (room : PackRoom (currentFrame z k P scan))
    (lt : Slot.formulaPeak Procedure.fieldSchema < (currentFrame z k P scan).arity)
    (law : lower z k P rest fallback orig scan room p f r)
    (ticket reply : Term 2)
    (sendKey : (currentFrame z k P scan).unarySymbols 7 = PhysicalLaunch.packCode ticket)
    (replyKey : (currentFrame z k P scan).unarySymbols 8 = PhysicalLaunch.packCode reply)
    (issuance : Pattern.eval (Stopping.two l A.code) ticket =
      Pattern.eval (Stopping.two l A.code) ((currentFrame z k P scan).code f))
    (response : Pattern.eval (Stopping.two l A.code) reply =
      Pattern.eval (Stopping.two l A.code) ((currentFrame z k P scan).code r))
    (key : Pattern.eval (Stopping.two l A.code) ((currentFrame z k P scan).code (Menu.gate p)) =
      program (Menu.gate (tableKey M k init policy A bound))) :
    physical z k P rest fallback orig scan M init policy bound
      (lowerCode z k P rest fallback orig scan room lt law) := by
  let S := currentFrame z k P scan
  let G := baseAt (fields z k P) k (frame k P) (LaunchLog.initial (Slot.Launch.symbols scan))
  have live := LaunchLog.inputs bound
  have row := PhysicalLaunch.menuRead (L := language k) room (session z k P rest fallback)
    (rise (rise (launchInput orig))) (.var 0) p (f := f) (r := r)
    (Δ := assumptions z k P rest fallback orig)
    law lt (good z k P scan) (valid z k P) G live
    (PhysicalLaunch.ticketAt (good z k P scan) room live sendKey issuance)
    (PhysicalLaunch.replyAtCode (good z k P scan) room live replyKey response)
  exact row.shift rfl (sameMenu k M init policy bound S room.base (slots z k P) key)

end Reader
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
