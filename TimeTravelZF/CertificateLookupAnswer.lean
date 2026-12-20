import TimeTravelZF.CertificateLookupBody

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

def answered :=
  let w := (z.withJournal k P).retained k
  let S := z.frame k P
  let σ := Layout.slotsFor k z.input
  HistoryRow (language k) hypotheses (inner width) ((w.opened k).tail 0)
    (arrow (S.form σ (z.absent k P)) (z.answerAt k P))

def lookupAnswer (safe : Proof hypotheses (well (inner width) (z.answerAt k P.guarded))) :
    z.answered k P.guarded := by
  let S := z.frame k P.guarded
  let σ := Layout.slotsFor k z.input
  let w := (z.withJournal k P.guarded).retained k
  have ok := z.guardedFrame k P
  have v := Template.Root.fields (Δ₂ := hypotheses) k width z.symbol
  have wf := arrowOk (S.formulaOk ok v located)
    (arrowOk (S.formulaOk ok v (z.absent k P.guarded)) safe)
  have e := z.applyBody k P.guarded
  have bound := Translation.moveWell e wf
  have arg := S.exprOk ok (σ 0) (v.valid 0) receiverAddress
  have r : w.Fact k (instanceOf (z.loggedBody k P.guarded) (z.receiverTerm k P.guarded)) :=
    ⟨_,specializeRow ((w.opened k).valid 0) bound arg (z.archived k P.guarded).check⟩
  exact HistoryRow.apply (Row.history (Row.cast r e) (language k)) (z.location k P)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
