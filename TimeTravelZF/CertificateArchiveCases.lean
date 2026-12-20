import TimeTravelZF.CertificateSessionAlternatives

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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (twin rebuilt)
open Template (HistoryRow Row)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Synthesis renaming request → requestWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register renaming pack → returnWord
open Dynamic


open Inaccessible.Induction (language)
open FamilyCode (inner)
def returnCases (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29) :=
  let D := z.service k P.guarded rest fallback cmd
  let u := (z.withJournal k P.guarded).retained k
  Slot.Alternatives (z.frame k P.guarded) D (z.guardedFrame k P)
    (Template.Root.fields k width z.symbol) (u.opened k)
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig) baseState.current

def rejectReturn (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)
    (proofs : z.returnCases k P rest fallback cmd orig) :
    z.conclusionAt k P.guarded (z.initialReturn k P.guarded rest fallback orig).neg := by
  let D := z.service k P.guarded rest fallback cmd
  let Q := z.bind k P.guarded
  let u := (z.withJournal k P.guarded).retained k
  have pop : Template.Standard.Populated (u.opened k) :=
    Template.Standard.populated (u.withSaved k).outer (u.contentsOk k)
  have bound := Nat.lt_of_lt_of_le (framePair k) (z.frameSize k P.guarded)
  rw [z.initService k P.guarded rest fallback cmd orig]
  exact (z.frame k P.guarded).ruleOut D (Q.returns k (frameWidth k) (frameController k))
    (z.retentionFits k P.guarded) bound (Q.fits k (frameWidth k))
    (z.guardedFrame k P) (Template.Root.fields k width z.symbol) pop
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig)
    baseState.current (z.preparedAt k P) proofs

def answerFromCases (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)
    (proofs : (z.switched k P).returnCases k P rest fallback cmd orig) :
    let w := z.switched k P
    let u := (w.withJournal k P.guarded).retained k
    HistoryRow (language k) hypotheses (inner width) ((u.opened k).tail 0)
      (w.answerAt k P.guarded) :=
  z.answerAfterDenial k P rest fallback orig
    ((z.switched k P).rejectReturn k P rest fallback cmd orig proofs)

def creditFromCases (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)
    (proofs : (z.switched k P).returnCases k P rest fallback cmd orig) :
    (z.switched k P).conclusionAt k P.guarded receiverCredit :=
  z.creditAfterDenial k P rest fallback orig
    ((z.switched k P).rejectReturn k P rest fallback cmd orig proofs)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
