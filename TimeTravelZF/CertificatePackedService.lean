
import TimeTravelZF.CertificatePackedController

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
open Admission.Verify.Issue.Journal.Return (Blueprint)
open AnswerCode.Route.Service (rootSlots atRootFrame rootTerm fromRoot rootedGood)
open PathFold.Packed
variable {Ξ : List (Formula 2)} [Rooted Ξ]

variable (guard : Term 2)

def responseControllerValid
    (ok : ∀ u, Proof Ξ (well (.unary .succ u) (guard.subst ρ))) :
    (z.responseController k P rest fallback cmd guard).Valid Ξ := by
  constructor
  · rw [responseControllerSlot]
    exact rootedGood ((z.catalogFields k P).guardedFrame k (fullPorts k P))
  · rw [responseControllerGuard]
    exact ok

def responseControllerSupport (space : SiteRoom k (z.serviceSlot k P))
    (ok : ∀ {Γ : List (Formula 2)} [Rooted Γ] (u : Term 2),
      Proof Γ (well (.unary .succ u) (guard.subst ρ))) :
    (z.responseController k P rest fallback cmd guard).Support := by
  refine ⟨z.catalogFields k P,?_,?_,?_⟩
  · intro Γ h
    exact z.responseControllerValid k P rest fallback cmd guard ok
  · rw [responseControllerSlot]
    exact space
  · intro Γ h
    rw [responseControllerSlot]
    exact z.rootedGate k P

def responseControllerStep (L : HistoryInduction.Language)
    (ok : ∀ {Γ : List (Formula 2)} [Rooted Γ] (u : Term 2),
      Proof Γ (well (.unary .succ u) (guard.subst ρ))) :
    let B := z.responseController k (responsePorts k P) rest fallback cmd guard
    (B.machine B.profile.branch L).step :=
  (z.responseControllerSupport k (responsePorts k P) rest fallback cmd guard
    (z.responseRoom k P).journal ok).step L

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
