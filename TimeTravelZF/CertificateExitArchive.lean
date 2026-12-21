import TimeTravelZF.CertificateRaisedLookup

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

def numberScope :=
  let D := z.screenedService k P.guarded rest fallback cmd
  let u := (z.withJournal k P.guarded).screenedJournal k P.guarded
  (z.frame k P.guarded).resultScope D (z.guardedFrame k P) (Template.Root.fields k width z.symbol)
    (u.opened k) (.var 20) (.var 17) baseState.log (requestData orig) (.var 27)
    (requestState orig) baseState.current

def exitAddress :=
  Slot.resultAddress (z.screenedService k P.guarded rest fallback cmd)
    (.var 20) (.var 17) baseState.log (requestData orig) (requestState orig) baseState.current

def exitFiles :
    let G := z.numberScope k P rest fallback cmd orig
    let w := Term.unary .succ (inner width)
    Row hypotheses w (G.tail 0) (raisedGoal (z.archive k)) ×
      Row hypotheses w (G.tail 0) (raisedGoal (z.credit k)) := by
  let Q := P.guarded
  let D := z.screenedService k Q rest fallback cmd
  let u := (z.withJournal k Q).screenedJournal k Q
  let S := z.frame k Q
  let σ := z.liftedSlots k
  let G := z.numberScope k P rest fallback cmd orig
  let B := Slot.trialReady D (.var 20) (.var 17) baseState.current
  let x := Restart.payload (.var 20) baseState.current (.var 17)
    (TreeScan.Travel.pair baseState.log (requestData orig))
  let C := Slot.resultAt D (.var 20) (.var 17) baseState.log (requestData orig) (.var 27)
    (requestState orig) baseState.current
  let Γ := C :: Slot.trial D B x (.var 27) (requestState orig)
  exact u.archiveUnder k (Γ.map (S.form σ)) (G.valid 0)

def exitAccess :
    let R := fullPorts k P
    let w := z.catalogFields k P
    let G := w.numberScope k R rest fallback cmd orig
    let S := w.frame k R.guarded
    let σ := w.liftedSlots k
    let t := w.exitAddress k R rest fallback cmd orig
    Row hypotheses (.unary .succ (inner width)) (G.tail 0)
      (S.form σ (mem (rise (.var (n := 29) 10)) t)) ×
    Row hypotheses (.unary .succ (inner width)) (G.tail 0)
      (S.form σ (w.numberAbsent k R.guarded t)) := by
  let R := fullPorts k P
  let Q := R.guarded
  let w := z.catalogFields k P
  let D := w.screenedService k Q rest fallback cmd
  let u := (w.withJournal k Q).screenedJournal k Q
  let S := w.frame k Q
  let t := w.exitAddress k R rest fallback cmd orig
  have room := w.sessionRoom k (reserveScreen (receiverPorts k P) k)
  have r := S.resultAccess D (raw := w.rawAt k Q) (adm := w.siteAtFrame k Q)
    room.sets.toSeedRoom rfl rfl (w.guardedFrame k R) (Template.Root.fields k width w.symbol)
    (u.opened k) (.var 20) (.var 17) baseState.log (requestData orig) (.var 27)
    (requestState orig) baseState.current
  have e := z.catalogInspection k P t (w.liftedSlots k)
  exact ⟨r.1, r.2.cast (pairMove 3 e.symmEq (.refl bottom))⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields