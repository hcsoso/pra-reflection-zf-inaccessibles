import TimeTravelZF.CertificateLedgerExit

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

open Admission.Verify.Issue.Journal.Return (Blueprint)
open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site.Trip.Issued

set_option maxHeartbeats 850000

open Admission.Verify.Ceiling (HeaderBound)
open Template.Bundle.Destination (headerOk)
set_option maxHeartbeats 250000
set_option pp.maxSteps 310

open TreeScan.Travel
open JournalExtension (book)
open Admission.Verify.Issue.Journal (answerTable)

theorem mappedSite (gate : Program 1) (f : Fin 29 → Term 30) :
    (oldSites gate (.var 10)).subst f = oldSites gate (f 10) := by
  simp only [oldSites,Inputs.Archive.Entries.allAt,Inputs.passes,Inputs.bad,TreeScan.Travel.pair,size,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]

theorem mappedSolvent (test : Program 1) (f : Fin 29 → Term 30) :
    (solvent test (.var 10)).subst f = solvent test (f 10) := by
  unfold solvent
  rw [Inaccessible.Induction.Stored.substValid]
  rfl

def fromMapped (s : Slot 2) (v : Pattern.Slots 2 30) (f : Fin 29 → Term 30)
    {A : Formula 29} {C : Formula 30} (eq : A.subst f = C)
    {B : AnswerCode.Route.Compiler.Layout} {S : Site B}
    (r : S.fact (s.form v C)) : S.fact (s.form (s.plug v f) A) := by
  rw [s.plugForm,eq]
  exact r

def mappedRecords {B : AnswerCode.Route.Compiler.Layout} (S : Site B)
    (s : Slot 2) (v : Pattern.Slots 2 30) (f : Fin 29 → Term 30) (l : Term 30)
    (hl : f 10 = l) (test gate price : Program 1) (scanner : Program 3)
    (guard : Term 2) (A : Formula 30)
    (eq : (Dynamic.Cycle.finish k (Dynamic.Cycle.fileAt price scanner)).subst f = A)
    (cash : S.fact (s.form v (solvent test l)))
    (sites : S.fact (s.form v (oldSites gate l)))
    (log : S.fact (book (s.plug v f 0 10) guard answerTable))
    (cycle : S.fact (s.form v A))
    {T : Type} (use :
      S.fact (s.form (s.plug v f) (solvent test (.var 10))) →
      S.fact (s.form (s.plug v f) (oldSites gate (.var 10))) →
      S.fact (book (s.plug v f 0 10) guard answerTable) →
      S.fact (s.form (s.plug v f) (Dynamic.Cycle.finish k (Dynamic.Cycle.fileAt price scanner))) →
      T) : T := by
  subst l
  exact use (fromMapped s v f (mappedSolvent test f) (S := S) cash)
    (fromMapped s v f (mappedSite gate f) (S := S) sites) log
    (fromMapped s v f eq (S := S) cycle)


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields