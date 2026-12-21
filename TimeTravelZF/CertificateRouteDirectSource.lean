import TimeTravelZF.CertificateRouteDirect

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
set_option maxHeartbeats 90000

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




open AnswerCode.Route.Service (Site)

open AnswerCode.Route.Service.Site (Supply)


open AnswerCode.Route.Service (chargeLaw needed values body packedFrame ρ)
open AnswerCode.Route.Service.Site (Address)


open AnswerCode.Route.Service.Site

def sourceSupply : Supply (z.screenLayout k P) := by
  let w := z.catalogFields k P
  let R := fullPorts k P
  let Q := R.guarded
  let j := w.withJournal k Q
  let u := j.screenedJournal k Q
  let s := w.frame k Q
  have v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have good := w.guardedFrame k R
  have a := s.formulaOk good v (ready k)
  have b := s.formulaOk good v (grade k)
  have c := s.formulaOk good v (moving k)
  have ctx := (u.opened k).valid 0
  have left := j.screenReady k Q
  have mid := j.screenGrade k Q
  have right := j.screenMoving k Q
  let row : j.screenFact k Q (Trip.screenInputs k) :=
    ⟨_,Assembly.pairRow ctx a (andOk b c) left.check (Assembly.pairRow ctx b c mid.check right.check)⟩
  exact ⟨_,andOk a (andOk b c),row.history (language k)⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields