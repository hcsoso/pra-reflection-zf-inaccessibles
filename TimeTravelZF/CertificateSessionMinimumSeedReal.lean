import TimeTravelZF.CertificateSessionMinimumSeedDeny
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program Stopping PRLogic PRA Scan Assembly Parameter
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
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Template (HistoryRow)
open ScannerCode (fixedP)
open Slot.compiled (three fixed)


open Mode.Screen
open Slot.compiled (less)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger

open Slot.compiled (siteInput siteIndex)
open Slot (termPeak)


open Template.Bundle (Family)
open Template (pairMove)
open Inaccessible.Induction
open FamilyCode (inspectAtomOk inner)


open Template.Bundle (shifted shifting shiftOk)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template.Boot (edgeOk)

def initialAgreement (ok : (z.frame k P).Good hypotheses)
    (room : ScreenRoom k (z.frame k P)) :
    let u := z.savedFields k P
    Proof hypotheses (.eq (Assembly.neg (u.initial k (u.predecessor k)))
      (((z.screenData k P ok).extension k).deny.atArgs (z.startSlots k 0))) := by
  let A := (z.screenData k P ok).extension k
  let v := z.startValid k
  have e := A.align v.stable (directValid (v.valid 0)).stable (fun _ => .refl _)
  exact pairMove 3 ((z.startAgreement k P ok room).eqTrans e) (.refl _)

def actualInitial :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    let ok := w.guardedFrame k (fullPorts k P)
    let u := w.savedFields k Q
    Proof hypotheses (.eq (Assembly.neg (u.initial k (u.predecessor k)))
      (((w.realData k Q ok).extension k).deny.atArgs (w.startSlots k 0))) := by
  intro w Q ok u
  let r := w.initialAgreement k Q ok (w.screenRoom k (receiverPorts k P))
  let e := Family.changeCredit (hp := w.priorClosed k) (ha := answerClosed) k
    (w.cashFamily k Q ok) (w.realCredit k Q ok) (w.journalFamily k Q ok)
    (z.creditMatch k P) (direct (w.startSlots k 0))
  exact r.eqTrans e

def afterSeed (A : Term 2) (a : Proof hypotheses (well (.unary .succ width) A)) :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    let ok := w.guardedFrame k (fullPorts k P)
    let u := w.savedFields k Q
    let G := (u.launching k).up.push a
    Template.Row hypotheses (.unary .succ width) (G.tail 0)
      (((w.realData k Q ok).extension k).deny.atArgs (shifted (w.startSlots k 0))) := by
  intro w Q ok u G
  let B := ((w.realData k Q ok).extension k).deny
  let v := w.startValid k
  have e := B.move (shifting (directValid (v.valid 0)).stable
    (directValid (shiftOk (v.valid 0))).stable (fun _ => .refl _))
  have y := mapTwo Shift.form (z.actualInitial k P) (Proof.refl .zero)
  have good := Lifting.weaken (negOk (u.initialOk k (edgeOk k width u.symbol)))
  let r : Template.Row hypotheses (.unary .succ width) (G.tail 0)
      (raisedGoal (Assembly.neg (u.initial k (u.predecessor k)))) :=
    ⟨_,underPrefix (g := (ambient k).tail 1) [A] (G.valid 0) good⟩
  exact r.cast (y.eqTrans e)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
