import TimeTravelZF.CertificateRouteLocate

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


open AnswerCode.Route.Concrete


def exitWithService (branch : Program 3)
    (service : (z.exitPlan k P rest fallback cmd orig branch).Service hypotheses) :
    let R := fullPorts k P
    let w := z.catalogFields k P
    let G := w.numberScope k R rest fallback cmd orig
    HistoryRow (language k) hypotheses (.unary .succ (inner width)) (G.tail 0) bottom := by
  let R := fullPorts k P
  let w := z.catalogFields k P
  let G := w.numberScope k R rest fallback cmd orig
  let t := w.exitAddress k R rest fallback cmd orig
  have v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have arg := (w.frame k R.guarded).exprOk (w.guardedFrame k R) _ (v.up.valid 0) t
  have h := (z.exitPlan k P rest fallback cmd orig branch).admit (G.valid 0) arg
    (.logical (.premise .zero)) service
  exact z.exitRefutation k P rest fallback cmd orig branch h

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields