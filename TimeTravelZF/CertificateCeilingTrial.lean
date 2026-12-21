
import TimeTravelZF.CertificateCeilingMap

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

def serviceCost : Slot.compiled (z.serviceSlot k P) localInputs
    (.binary (Fuel.price k) rootWidth AnswerCode.Route.Service.source)
    ((z.catalogFields k P).screenedService k (fullPorts k P).guarded rest fallback cmd).fuel := by
  let s := z.serviceSlot k P
  change Slot.compiled s localInputs _ (Slot.unaryMark (.zero s.arity))
  rw [Slot.compiled,Slot.markCode]
  have eq : s.unarySymbols 0 = Term.binary (Fuel.price k) rootWidth AnswerCode.Route.Service.source := by
    change (Layout.symbol k).subst ρ = _
    simp only [Layout.symbol,Term.subst_binary,Term.subst]
    rfl
  change Proof localInputs (.eq _ (RootCode.gate (s.unarySymbols 0)))
  rw [eq]
  exact (RootCode.yes _ _ (Fuel.priceOk (Δ := localInputs) k rootWidth AnswerCode.Route.Service.source)).symmEq

theorem trialIndex :
    let w := z.catalogFields k P
    let R := fullPorts k P
    let D := w.screenedService k R.guarded rest fallback cmd
    w.trialArguments k R rest fallback cmd orig 21 =
      (Admission.Verify.Ceiling.physical k).subst (plugCost D.fuel (rise (.var (n := 29) 20))) := by
  dsimp only
  rw [plugged]
  rfl

def trialAligned (σ : Fin 30 → Term 2)
    (room : Slot.termPeak (Admission.Verify.Ceiling.physical k) < (z.serviceSlot k P).arity) :
    let w := z.catalogFields k P
    let R := fullPorts k P
    let s := z.serviceSlot k P
    Proof localInputs (.eq (s.expr σ (w.trialArguments k R rest fallback cmd orig 21))
      (physicalAt k (s.expr σ (rise (.var (n := 29) 20))))) := by
  dsimp only
  rw [trialIndex]
  exact align (z.serviceCost k P rest fallback cmd) room σ _


def trialBound (σ : Fin 30 → Term 2) {width : Term 2}
    (ok : Proof localInputs (expression width (σ 21)))
    (room : Slot.termPeak (Admission.Verify.Ceiling.physical k) < (z.serviceSlot k P).arity) :
    let w := z.catalogFields k P
    let R := fullPorts k P
    let s := z.serviceSlot k P
    HeaderBound localInputs k width (s.expr σ (w.trialArguments k R rest fallback cmd orig 21))
      (σ 21) :=
  ⟨ok,z.trialAligned k P rest fallback cmd orig σ room⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields