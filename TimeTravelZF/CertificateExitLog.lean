import TimeTravelZF.CertificateSessionLogTrace

set_option autoImplicit false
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


def exitLog :=
  Slot.resultLog (z.screenedService k P.guarded rest fallback cmd)
    (.var 20) (.var 17) baseState.log (requestData orig) (requestState orig) baseState.current

def logReturn :
    let R := fullPorts k P
    let w := z.catalogFields k P
    let G := w.numberScope k R rest fallback cmd orig
    let S := w.frame k R.guarded
    let log := w.exitLog k R rest fallback cmd orig
    Row hypotheses (.unary .succ (inner width)) (G.tail 0)
      (S.form (w.liftedSlots k) (Dynamic.Session.returnsTo (w.ordinaryAtFrame k R.guarded)
        (rise baseState.log) log)) := by
  let R := fullPorts k P
  let Q := R.guarded
  let w := z.catalogFields k P
  let D := w.screenedService k Q rest fallback cmd
  let u := (w.withJournal k Q).screenedJournal k Q
  let S := w.frame k Q
  have room := w.sessionRoom k (reserveScreen (receiverPorts k P) k)
  have r := S.logTrace D (raw := w.rawAt k Q) (adm := w.siteAtFrame k Q)
    room.sets.toSeedRoom rfl (w.guardedFrame k R) (Template.Root.fields k width w.symbol)
    (u.opened k) (.var 20) (.var 17) baseState.log (requestData orig) (.var 27)
    (requestState orig) baseState.current
  have e := z.catalogInspection k P (.var 0) (extend (w.liftedSlots k))
  exact r.cast (mapTwo .nodeCode (.refl _) (pairMove 3 (.refl _)
    (pairMove 3 (pairMove 3 e.symmEq (.refl bottom)) (.refl _))))

def logSolvent :
    let R := fullPorts k P
    let w := z.catalogFields k P
    let G := w.numberScope k R rest fallback cmd orig
    let S := w.frame k R.guarded
    let log := w.exitLog k R rest fallback cmd orig
    HistoryRow (language k) hypotheses (.unary .succ (inner width)) (G.tail 0)
      (S.form (w.liftedSlots k) (solvent (w.ordinaryAtFrame k R.guarded) log)) := by
  let R := fullPorts k P
  let Q := R.guarded
  let w := z.catalogFields k P
  let G := w.numberScope k R rest fallback cmd orig
  let S := w.frame k Q
  let σ := Layout.slotsFor k w.input
  let log := w.exitLog k R rest fallback cmd orig
  let q := w.ordinaryAtFrame k Q
  have ok := w.guardedFrame k R
  have v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have file := (w.exitFiles k R rest fallback cmd orig).2
  have e := w.creditAgreement k Q (frameWidth k) (frameCredit k) σ
  have b := (S.binders ok).weaken (m := 29) (w := inner width) (e := σ) v
    (solvent q baseState.log)
  unfold solvent at b
  rw [Inaccessible.Induction.Stored.wkValid] at b
  have src := file.cast ((mapTwo Shift.form e (.refl _)).eqTrans b.symmEq)
  have ret := z.logReturn k P rest fallback cmd orig
  have rule := (Dynamic.Session.restoreBalance (slot := S) (Δ := []) q (rise baseState.log) log).run ok v.up G
  exact HistoryRow.apply (HistoryRow.apply (Row.history rule _) (ret.history _)) (src.history _)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields