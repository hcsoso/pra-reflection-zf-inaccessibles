import TimeTravelZF.CertificateRouteAddress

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




open AnswerCode.Route.Service (Site)


open AnswerCode.Route.Service (relocate packedFrame ρ)
theorem subInner : (inner width).subst ρ = inner (width.subst ρ) := by
  simp only [inner,Term.subst_unary]

def serviceSlot :=
  let w := z.catalogFields k P
  relocate (w.frame k (fullPorts k P).guarded)

def screenAddress :
    (z.screenSite k P).Address (z.serviceSlot k P) := by
  let w := z.catalogFields k P
  let R := fullPorts k P
  refine (z.screenSite k P).atTerm (w.frame k R.guarded) (w.guardedFrame k R)
    (Layout.slotsFor k w.input) ?_ receiverAddress rfl
  have v := packedFrame k width w.symbol
  rw [← subInner] at v
  exact v

def numericalAddress :
    (z.exitSite k P rest fallback cmd orig).Address (z.serviceSlot k P) := by
  let w := z.catalogFields k P
  let R := fullPorts k P
  let t := w.exitAddress k R rest fallback cmd orig
  refine (z.exitSite k P rest fallback cmd orig).atTerm (w.frame k R.guarded)
    (w.guardedFrame k R) (w.liftedSlots k) ?_ t rfl
  rw [liftedSlots,Pattern.substExtend]
  have v := packedFrame k width w.symbol
  rw [← subInner] at v
  exact v.up

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields