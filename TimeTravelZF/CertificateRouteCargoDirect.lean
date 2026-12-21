import TimeTravelZF.CertificateRouteCargoResult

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




def cycleFormula := Dynamic.Cycle.finish k (Dynamic.Cycle.fileAt (z.cost k P) (z.scanAt k P))

def screenCycle (cap : formulaPeak (Dynamic.Cycle.law k) < (z.frame k P.guarded).arity) :
    z.screenConclusion k P.guarded (z.cycleFormula k P.guarded) := by
  let Q := P.guarded
  let w := z.withJournal k Q
  let s := z.frame k Q
  let L := language k
  have gt := ((z.bind k Q).room k (frameWidth k)).wide
  have rule : Procedure s [] (.imp (moving k) (.imp (physical k)
      (.imp (z.sourceFormula k Q) (.imp (pages k) (z.cycleFormula k Q))))) := by
    refine .impIntro (.impIntro (.impIntro (.impIntro ?_)))
    exact Dynamic.Cycle.screen (f := z.cost k Q) (scanner := z.scanAt k Q)
      gt cap (.logical (.premise (.succ (.succ (.succ .zero)))))
      (join gt (.logical (.premise (.succ (.succ .zero))))
        (join gt (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  have r := rule.run (z.guardedFrame k P) (Template.Root.fields k width z.symbol)
    ((w.screenedJournal k Q).opened k)
  have a := HistoryRow.apply (Row.history r L) (Row.history (w.screenMoving k Q) L)
  have b := HistoryRow.apply a (Row.history (w.screenPhysical k Q) L)
  have c := HistoryRow.apply b (Row.history (z.screenSource k Q (z.guardedFrame k P)) L)
  exact HistoryRow.apply c (Row.history (w.screenPages k Q) L)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields