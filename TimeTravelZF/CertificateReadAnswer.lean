import TimeTravelZF.CertificateInstanceFormula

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

def answerWell : Proof hypotheses (well (inner width) (z.answerAt k P.guarded)) := by
  let S := z.frame k P.guarded
  have v := Template.Root.fields (Δ₂ := hypotheses) k width z.symbol
  have t := S.exprOk (z.guardedFrame k P) _ (v.valid 0) receiverAddress
  exact Instancing.preserves (AnswerCode.answerSafe ClaimCode.safe (inner width) (.var 1)) t

def readAnswer : z.answered k P.guarded := z.lookupAnswer k P (z.answerWell k P)

def answerAfterDenial (rest fallback : Program 3) (orig : Term 29)
    (denied : (z.switched k P).conclusionAt k P.guarded
      ((z.switched k P).initialReturn k P.guarded rest fallback orig).neg) :
    let w := z.switched k P
    let u := (w.withJournal k P.guarded).retained k
    HistoryRow (language k) hypotheses (inner width) ((u.opened k).tail 0)
      (w.answerAt k P.guarded) :=
  HistoryRow.apply ((z.switched k P).readAnswer k P)
    (HistoryRow.apply (z.ordinarySplit k P rest fallback orig) denied)

def receiverCredit :=
  match Inaccessible.Induction.Provenance.funded (.zero 1) receiverAddress with
  | .imp _ result => result
  | _ => .falsum

def creditAfterDenial (rest fallback : Program 3) (orig : Term 29)
    (denied : (z.switched k P).conclusionAt k P.guarded
      ((z.switched k P).initialReturn k P.guarded rest fallback orig).neg) :
    (z.switched k P).conclusionAt k P.guarded receiverCredit :=
  HistoryRow.apply ((z.switched k P).archivePayment k P)
    (HistoryRow.apply (z.ordinarySplit k P rest fallback orig) denied)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
