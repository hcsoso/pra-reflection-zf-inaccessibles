
import TimeTravelZF.CertificatePackedService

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

open Pattern (substCons substNum substExpr)
open FamilyCode (inspectAtom inspectAtomOk inspectCode conditional)
open AnswerCode.Route.Service (source)
open JournalExtension (book)

def priorTest :=
  Assembly.neg (inspectAtom (RootCode.gate z.test) (Layout.slotsFor k z.input))

theorem priorAt (σ : Pattern.Slots 2 29) :
    (z.priorTest k).subst ρ =
      Assembly.neg (inspectAtom (RootCode.gate (z.test.subst ρ)) σ) := by
  simp only [priorTest,Assembly.neg,arrow,bottom,Pattern.extend,Fin.cases_zero,inspectAtom,inspectCode,conditional,Fuel.compose,
    RootCode.gate,RootCode.guardTerm,equals,appCode,substCons,substNum,substExpr,
    Term.subst_ternary,Term.subst_binary,Term.subst_zero,Term.subst_one]
  rfl

omit [Rooted Ξ] in
def priorValid (u : Term 2) : Proof Ξ (well (.unary .succ u) ((z.priorTest k).subst ρ)) := by
  let c := Pattern.expr (n := 2) (m := 0) Fin.elim0 .zero
  let σ : Pattern.Slots 2 29 := fun _ _ => c
  have ok : Pattern.Valid Ξ u σ :=
    fun d _ => Pattern.exprProof (m := 0) Fin.elim0 (fun i => Fin.elim0 i) .zero
  rw [priorAt z k σ]
  exact negOk (inspectAtomOk ok (RootCode.gateOk _))

def responseStep (L : HistoryInduction.Language) :
    let B := z.responseController k (responsePorts k P) rest fallback cmd (z.priorTest k)
    (B.machine B.profile.branch L).step :=
  z.responseControllerStep k P rest fallback cmd (z.priorTest k) L (fun u => z.priorValid k u)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
