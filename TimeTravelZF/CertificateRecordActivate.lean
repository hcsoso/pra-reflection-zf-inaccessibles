import TimeTravelZF.CertificateRecordActive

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
set_option maxHeartbeats 180000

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

open Admission.Verify.Issue.Journal.Return (Blueprint)
open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site.Trip.Issued

set_option maxHeartbeats 850000

set_option pp.maxSteps 320
set_option maxHeartbeats 140000

def savedDirectAt {B : AnswerCode.Route.Compiler.Layout} (S : Site B)
    (s : Slot 2) (ok : s.Good hypotheses) (τ : Pattern.Slots 2 29)
    (v : Admissible localInputs (Pattern.replace ρ τ) (W B))
    (eq : B.argument = s.expr (τ 0) receiverAddress)
    (room : ResponseRoom k (relocate s))
    (row : S.fact ((relocate s).form (twice (Pattern.replace ρ τ)) (Frozen.Transit.copied k))) :=
  S.activateDirect s ok τ v eq room.copy room.address row

def savedTrialAt {B : AnswerCode.Route.Compiler.Layout} (S : Site B)
    (s : Slot 2) (ok : s.Good hypotheses) (τ : Pattern.Slots 2 m)
    (v : Admissible localInputs (Pattern.replace ρ τ) (W B))
    (t : Term m) (eq : B.argument = s.expr (τ 0) t)
    (room : ResponseRoom k (relocate s))
    (j : Fin 29 → Term m) (e : receiverAddress.subst j = t)
    (F : Formula m) (h : F = (Frozen.Transit.copied k).subst j)
    (row : S.fact ((relocate s).form (twice (Pattern.replace ρ τ)) F)) :
    S.Active k ((relocate s).plug (twice (Pattern.replace ρ τ)) j) := by
  subst F
  exact S.activateTrial s ok τ v t eq room.copy room.address j e row



end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields