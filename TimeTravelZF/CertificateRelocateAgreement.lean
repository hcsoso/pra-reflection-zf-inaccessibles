import TimeTravelZF.CertificateRelocateCertified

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
open ClaimCode.Path.ArithmeticRead (directValid direct)

def realAgreement :
    let w := z.catalogFields k P
    let R := fullPorts k P
    let Q := R.guarded
    let ok := w.guardedFrame k R
    let u := w.savedFields k Q
    Proof hypotheses (.eq (raisedGoal (u.denied k))
      (((w.realData k Q ok).extension k).deny.atArgs (w.afterOpening k))) := by
  intro w R Q ok u
  let A := ((w.screenData k Q ok).extension k).deny
  let v := (Template.Root.arguments (Δ₂ := hypotheses) k width w.symbol).up
  let h := mapTwo Shift.form (w.denialAgreement k Q ok (w.screenRoom k (receiverPorts k P)))
    (Proof.refl .zero)
  have e := A.move (shifting v.stable (directValid (w.afterOpeningOk k)).stable (fun _ => .refl _))
  let cash := Family.changeCredit (hp := w.priorClosed k) (ha := answerClosed) k
    (w.cashFamily k Q ok) (w.realCredit k Q ok) (w.journalFamily k Q ok)
    (z.creditMatch k P) (direct (w.afterOpening k))
  exact (h.eqTrans e).eqTrans cash

def sixDeep {a b c d e f h g w : Term 2}
    (ctx : Proof hypotheses (envOk w (cons a (cons b (cons c (cons d
      (cons e (cons f (cons h g)))))))))
    (ok : Proof hypotheses (well w h)) :
    Template.Row hypotheses w (cons a (cons b (cons c (cons d (cons e (cons f (cons h g))))))) h :=
  ⟨_,underPrefix (g := g) [a,b,c,d,e,f] ctx ok⟩

variable (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)

def trialDenialRow :
    let w := z.catalogFields k P
    let R := fullPorts k P
    let Q := R.guarded
    let ok := w.guardedFrame k R
    let G := w.numberScope k R rest fallback cmd orig
    Template.Row hypotheses (.unary .succ (inner width)) (G.tail 0)
      (raisedGoal (((w.realData k Q ok).extension k).deny.atArgs (w.afterOpening k))) := by
  intro w R Q ok G
  let u := w.savedFields k Q
  have good := Lifting.weaken (Lifting.weaken (u.deniedOk k))
  let ctx := G.valid 0
  let row := sixDeep ctx good
  exact row.cast (mapTwo Shift.form (z.realAgreement k P) (.refl .zero))


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields