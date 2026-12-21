
import TimeTravelZF.CertificateScreenCredit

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

def screenArchived : ((z.withJournal k P).screenedJournal k P).Fact k (cons (.numeral 4) (z.loggedBody k P)) := by
  let w := (z.withJournal k P).screenedJournal k P
  let σ := Layout.slotsFor k z.input
  have v : Slot.formulaPeak presence + 1 ≤ creditWidth :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have e := (z.frame k P).staticForm (Δ := hypotheses) (Pattern.extend σ) presence
    (Nat.le_trans v (Nat.le_trans (frameCredit k) (z.frameSize k P)))
  have t := z.inspectionAgreement k P (frameWidth k)
    (Nat.le_trans (fitsController k) (frameController k)) σ
  exact Row.cast (w.archiveProof k) (mapTwo .nodeCode (.refl _) (pairMove 3 e
    (pairMove 3 (pairMove 3 t (.refl bottom)) (.refl answerBody))))

def screenAnswered :=
  let w := (z.withJournal k P).screenedJournal k P
  let S := z.frame k P
  let σ := Layout.slotsFor k z.input
  HistoryRow (language k) hypotheses (inner width) ((w.opened k).tail 0)
    (arrow (S.form σ (z.absent k P)) (z.answerAt k P))

def screenLookup (safe : Proof hypotheses (well (inner width) (z.answerAt k P.guarded))) :
    z.screenAnswered k P.guarded := by
  let S := z.frame k P.guarded
  let σ := Layout.slotsFor k z.input
  let w := (z.withJournal k P.guarded).screenedJournal k P.guarded
  have ok := z.guardedFrame k P
  have v := Template.Root.fields (Δ₂ := hypotheses) k width z.symbol
  have wf := arrowOk (S.formulaOk ok v located)
    (arrowOk (S.formulaOk ok v (z.absent k P.guarded)) safe)
  have e := z.applyBody k P.guarded
  have bound := Translation.moveWell e wf
  have arg := S.exprOk ok (σ 0) (v.valid 0) receiverAddress
  have r : w.Fact k (instanceOf (z.loggedBody k P.guarded) (z.receiverTerm k P.guarded)) :=
    ⟨_,specializeRow ((w.opened k).valid 0) bound arg (z.screenArchived k P.guarded).check⟩
  exact HistoryRow.apply (Row.history (Row.cast r e) (language k)) (z.screenLocation k P)


def screenAnswer (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)
    (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig) :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    let u := (w.withJournal k Q).screenedJournal k Q
    HistoryRow (language k) hypotheses (inner width) ((u.opened k).tail 0)
      (w.answerAt k Q) := by
  let w := z.catalogFields k P
  exact HistoryRow.apply (w.screenLookup k (fullPorts k P) (w.answerWell k (fullPorts k P)))
    (z.screenAbsent k P rest fallback cmd orig proofs)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields