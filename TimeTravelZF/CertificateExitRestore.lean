import TimeTravelZF.CertificateExitLog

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



def logBody (log : Term 30) :=
  let S := z.frame k P
  let σ := extend (z.liftedSlots k)
  arrow (S.form σ (mem (rise log) (.var 0)))
    (arrow (S.form σ (prior (z.ordinaryAtFrame k P) (.var 0)).neg) raisedAnswer)

def logArchive :
    let R := fullPorts k P
    let w := z.catalogFields k P
    let G := w.numberScope k R rest fallback cmd orig
    let log := w.exitLog k R rest fallback cmd orig
    HistoryRow (language k) hypotheses (.unary .succ (inner width)) (G.tail 0)
      (cons (.numeral 4) (w.logBody k R.guarded log)) := by
  let R := fullPorts k P
  let Q := R.guarded
  let w := z.catalogFields k P
  let G := w.numberScope k R rest fallback cmd orig
  let S := w.frame k Q
  let log := w.exitLog k R rest fallback cmd orig
  let q := w.ordinaryAtFrame k Q
  have ok := w.guardedFrame k R
  have v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have file := (w.exitFiles k R rest fallback cmd orig).1
  have src := file.cast ((mapTwo Shift.form (w.archiveAgreement k Q) (.refl _)).eqTrans
    (w.liftLogged k Q))
  have ret := z.logReturn k P rest fallback cmd orig
  have rule := Template.moveArchive G
    (S.formulaOk ok v.up.up (mem (rise (rise baseState.log)) (.var 0)))
    (S.formulaOk ok v.up.up (mem (rise log) (.var 0)))
    (S.formulaOk ok v.up.up (prior q (.var 0)).neg) raisedAnswerOk
  exact HistoryRow.apply (HistoryRow.apply (rule.history _) (src.history _)) (ret.history _)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields