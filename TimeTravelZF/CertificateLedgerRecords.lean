import TimeTravelZF.CertificateLedgerSupply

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

open JournalExtension (book)
open Admission.Verify.Issue.Journal (answerTable)
open Admission.Verify.Issue.Journal.Return (Spec)

def localRecords {B : AnswerCode.Route.Compiler.Layout} {S : Site B} {ν : Pattern.Slots 2 29}
    (D : Spec localInputs k) (s : Slot 2) (test gate price : Program 1) (scanner : Program 3)
    (eq : D.slot = s) (testEq : test = D.test) (siteEq : gate = Mode.Screen.site k D.raw D.gate)
    (priceEq : price = D.fuel) (scanEq : scanner = D.scanner)
    (cash : S.fact (s.form ν (solvent test (.var 10))))
    (sites : S.fact (s.form ν (oldSites gate (.var 10))))
    (log : S.fact (book (ν 0 10) D.guard answerTable))
    (cycle : S.fact (s.form ν (Dynamic.Cycle.finish k (Dynamic.Cycle.fileAt price scanner)))) :
    Records S (language k) D ν := by
  subst s test gate price scanner
  exact ⟨Row.history cash _,Row.history sites _,Row.history log _,cycle⟩

def selectedRecords {B : AnswerCode.Route.Compiler.Layout} (S : Site B) (ν : Pattern.Slots 2 29) :=
  let w := selected k z P
  let Q := channels k P
  localRecords k (S := S) (ν := ν) (chosen k z P rest fallback cmd)
    (z.serviceSlot k (responsePorts k P)) (Mode.Screen.ordinary k (w.rawAt k Q))
    (w.screenAt k Q) (w.cost k Q) (w.scanAt k Q)
    (chosenSlot k z P rest fallback cmd) rfl rfl rfl rfl

def threeFacts {B : AnswerCode.Route.Compiler.Layout} (root : Site B)
    (pre : List (Supply B)) (a b c : Supply B) (xs : List (Supply B)) :
    let S := Supply.add root (pre ++ a :: b :: c :: xs)
    S.fact (Supply.lift a) × S.fact (Supply.lift b) × S.fact (Supply.lift c) :=
  ⟨Supply.access root pre (b :: c :: xs) a,
    savedAccess root pre [a] (c :: xs) b,savedAccess root pre [a,b] xs c⟩


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields