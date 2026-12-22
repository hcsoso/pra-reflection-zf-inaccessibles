import TimeTravelZF.CertificateRelocateCertificate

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
set_option maxHeartbeats 450000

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



open Template.Standard (Admissible)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service (relocate)
open AnswerCode.Route.Service.Site.Trip (twice twiceOk across)

def certificateAccess (S : Site (z.exitLayout k P rest fallback cmd orig))
    (ys zs : List (Supply (z.exitLayout k P rest fallback cmd orig))) :
    let w := z.catalogFields k P
    let R := fullPorts k P
    (Supply.add S (ys ++ z.certificateSupply k P rest fallback cmd orig :: zs)).fact
      ((z.serviceSlot k P).form (w.exitSlots k) (w.certificateFormula k R rest fallback cmd orig)) := by
  intro w R
  let h := Supply.access S ys zs (z.certificateSupply k P rest fallback cmd orig)
  exact Row.cast h (across (w.frame k R.guarded) (w.guardedFrame k R) (w.liftedSlots k)
    (z.exitFrameOk k P rest fallback cmd orig) (w.certificateFormula k R rest fallback cmd orig))

def cycleAccess (cap : formulaPeak (Dynamic.Cycle.law k) < (z.serviceSlot k P).arity)
    (S : Site (z.screenLayout k P)) (ys zs : List (Supply (z.screenLayout k P))) :
    let w := z.catalogFields k P
    let R := fullPorts k P
    (Supply.add S (ys ++ z.directCycleSupply k P cap :: zs)).fact
      ((z.serviceSlot k P).form (w.screenSlots k) (w.cycleFormula k R.guarded)) := by
  intro w R
  let h := Supply.access S ys zs (z.directCycleSupply k P cap)
  exact Row.cast h (across (w.frame k R.guarded) (w.guardedFrame k R) (Layout.slotsFor k w.input)
    (z.screenFrameOk k P) (w.cycleFormula k R.guarded))


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields