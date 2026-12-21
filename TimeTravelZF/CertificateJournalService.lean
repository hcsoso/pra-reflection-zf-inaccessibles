
import TimeTravelZF.CertificateJournalSiteRoom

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



open Admission.Verify.Issue.Journal (Saved slots siteList)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Checked renaming next → nextLog
variable {v : Fin 8 → Term 2} {a d i y width context : Term 2} {t : Fin 7 → Term 2}

def updateReplySites
    (room : ResponseRoom k (z.serviceSlot k P))
    (valid : Template.Standard.Admissible localInputs (Admission.Verify.Issue.Journal.slots v a d t) width)
    (h : let w := z.catalogFields k P
         let Q := (fullPorts k P).guarded
         let D := w.screenedService k Q rest fallback cmd
         Saved localInputs (z.serviceSlot k P) k D.test D.fuel D.scanner w width context v a d i y t)
    (old : let w := z.catalogFields k P
           let Q := (fullPorts k P).guarded
           Row localInputs width context ((z.serviceSlot k P).form (Admission.Verify.Issue.Journal.slots v a d t)
             (oldSites (w.screenAt k Q) (.var 6)))) :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    Row localInputs width context ((z.serviceSlot k P).form (Admission.Verify.Issue.Journal.slots v a d t)
      (oldSites (w.screenAt k Q) (nextLog k))) :=
  h.sites (raw := (z.catalogFields k P).rawAt k (fullPorts k P).guarded)
    room.journal (z.serviceGood k P) valid (z.serviceGate k P) old

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields