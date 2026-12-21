import TimeTravelZF.CertificateScreenArchive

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
def screenCases (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29) :=
  let D := z.screenedService k P.guarded rest fallback cmd
  let u := (z.withJournal k P.guarded).screenedJournal k P.guarded
  Slot.ContractCases (z.frame k P.guarded) D (z.guardedFrame k P)
    (Template.Root.fields k width z.symbol) (u.opened k)
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig) baseState.current

def rejectScreen (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)
    (size : Dynamic.Session.SessionRoom k (z.frame k P.guarded))
    (proofs : z.screenCases k P rest fallback cmd orig) :
    z.screenConclusion k P.guarded (z.screenInitial k P.guarded rest fallback orig).neg := by
  let D := z.screenedService k P.guarded rest fallback cmd
  let Q := z.bind k P.guarded
  let u := (z.withJournal k P.guarded).screenedJournal k P.guarded
  have pop : Template.Standard.Populated (u.opened k) :=
    Template.Standard.populated (u.withSaved k).outer (u.contentsOk k)
  exact (z.frame k P.guarded).ruleOutContract D (Q.returns k (frameWidth k) (frameController k))
    size (Q.fits k (frameWidth k))
    (z.guardedFrame k P) (Template.Root.fields k width z.symbol) pop
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig)
    baseState.current (z.screenPrepared k P) proofs

def rejectDispatch (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)
    (proofs : z.screenCases k ((reserveScreen P k).sized k) rest fallback cmd orig) :
    let Q := ((reserveScreen P k).sized k).guarded
    z.screenConclusion k Q (dispatchAt k (z.cost k Q)).neg := by
  let R := (reserveScreen P k).sized k
  let Q := R.guarded
  let w := z.withJournal k Q
  let G := (w.screenedJournal k Q).opened k
  let L := Inaccessible.Induction.language k
  let A := dispatchAt k (z.cost k Q)
  let B := z.screenInitial k Q rest fallback orig
  have ok := z.guardedFrame k R
  have v := Template.Root.fields (Δ₂ := hypotheses) k width z.symbol
  have r := (z.screenRule k Q rest fallback orig).run ok v G
  have a := HistoryRow.apply (Row.history r L) (z.screenPrepared k R)
  have b := HistoryRow.apply a (Row.history (w.screenGrade k Q) L)
  have c := HistoryRow.apply b (z.screenCargo k R)
  have d := HistoryRow.apply c (Row.history (w.screenSites k Q (z.screenRoom k P) ok) L)
  have no := z.rejectScreen k R rest fallback cmd orig (z.sessionRoom k (reserveScreen P k)) proofs
  have law : Procedure (z.frame k Q) [] (.imp (.imp A B) (.imp B.neg A.neg)) :=
    .impIntro (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero)))
      (.impElim (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero))))))
  exact HistoryRow.apply (HistoryRow.apply (Row.history (law.run ok v G) L) d) no

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields