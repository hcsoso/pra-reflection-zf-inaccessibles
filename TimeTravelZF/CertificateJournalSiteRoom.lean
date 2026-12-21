
import TimeTravelZF.CertificateJournalSiteGate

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
set_option maxHeartbeats 350000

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




variable (cp : formulaPeak (Frozen.Transit.copyLaw k) < (z.serviceSlot k P).arity)
variable (cap : formulaPeak (Dynamic.Cycle.law k) < (z.serviceSlot k P).arity)




open Admission.Verify.Ceiling (HeaderBound physical physicalAt plugCost align plugged)
open AnswerCode.Route.Service (rootWidth)
open AnswerCode.Route.Compiler.Layout (localInputs)



open Admission.Verify.Issue.Journal (SiteRoom)
open Parameter (Capacity)

structure ResponseRoom (k : Nat) (S : Slot 2) : Prop where
  journal : SiteRoom k S
  copy : Slot.formulaPeak (Frozen.Transit.copyLaw k) < S.arity
  issue : Slot.formulaPeak (Frozen.Transit.issueLaw k) < S.arity
  address : Slot.termPeak receiverAddress < S.arity
  delivery : deliveryWidth k < S.arity

def responseCapacity (k : Nat) : Capacity (ResponseRoom k) := by derive_capacity

def responsePorts (k : Nat) (P : Ports) : Ports :=
  { P with minimumArity := max P.minimumArity (responseCapacity k).width }

theorem responseRoom : ResponseRoom k (z.serviceSlot k (responsePorts k P)) := by
  have q := Nat.le_max_right P.minimumArity (responseCapacity k).width
  have a := Nat.le_trans q (Nat.le_max_left _ (formulaPeak (catalogLaw k) + 1))
  have b := Nat.le_trans a (Nat.le_max_left _ (screenCapacity k).width)
  have c := Nat.le_trans b (Nat.le_max_left _ (Dynamic.Session.sessionCapacity k).width)
  exact (responseCapacity k).fits _ (Nat.le_trans c (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))

def serviceGood : (z.serviceSlot k P).Good localInputs :=
  AnswerCode.Route.Service.good ((z.catalogFields k P).guardedFrame k (fullPorts k P))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields