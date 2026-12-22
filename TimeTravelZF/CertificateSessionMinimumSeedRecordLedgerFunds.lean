import TimeTravelZF.CertificateSessionMinimumSeedRecordLedgerStart
import TimeTravelZF.CertificateSessionMinimumSeedRecordSupplies
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports)
open Template (HistoryRow)
open FamilyCode (inner)
open Inaccessible.Induction (language)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Dynamic.Session.CommandProof (Actions FixedBranches route)
variable (z : Fields) (k : Nat) (P : Ports) (rest fallback : Program 3) (orig : Term 29)
set_option maxHeartbeats 750000
open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued
open Pattern (extend)
open Dynamic.Session.CommandProof (minimumLaw)
open Slot.Launch (combined symbols)
variable (scan code : Term 2)
set_option pp.maxSteps 150
open Dynamic.Session (controllerSend controllerReply serviceWidth)
open Pattern (Slots)
open Template.Standard (Admissible)
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Slot.Launch (Symbols)
open LaunchLog (seedStack)
set_option maxRecDepth 9000
variable (T : Symbols) (r : Actions) (a : SeedArgs) (σ : Slots 2 29)
open AnswerCode.Route.Service (Site ρ relocate)
open AnswerCode.Route.Service.Site (Supply)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service.Site.Trip (twice twiceOk across)
open Admission.Verify.Ceiling (HeaderBound)
open Template.Bundle.Destination (headerOk)
variable (v : Admissible hypotheses σ width)
open Template (Row pairMove)
open TreeScan.Travel (mem)
open Walk (Action)
variable (books : z.recordBegin k P rest fallback T a σ)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open AnswerCode.Route.Service.Site
variable (h : Admissible localInputs (Pattern.replace ρ σ) (width.subst ρ))

def recordScreened : Supply (z.recordLayout k P rest fallback T a σ v) := by
  let w := z.catalogFields k (firstPorts k P T)
  let R := fullPorts k (firstPorts k P T)
  let Q := R.guarded
  let log := z.seedLog k P rest fallback T a
  let ok := w.guardedFrame k R
  let s := z.seedFrame k P T
  let good := s.formulaOk ok v.up (oldSites (w.screenAt k Q) log)
  let C := a.response (z.seedRun k P rest fallback T.scan (.zero 2))
  let src : Procedure s [C] C := .logical (.premise .zero)
  let sites := src.conjLeft.conjLeft.conjLeft.conjRight.conjRight.conjLeft.conjRight.conjRight
  let G := z.answerScope k P rest fallback T a σ v
  let row := (Procedure.impIntro sites).run ok v.up G
  let cert := z.recordCertificate k P rest fallback T a σ v
  exact ⟨_,good,HistoryRow.apply (row.history (language k)) cert.row⟩

include books

def recordCash : Supply (z.recordLayout k P rest fallback T a σ v) := by
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  let R := fullPorts k Q
  let log := z.seedLog k P rest fallback T a
  let ok := w.guardedFrame k R
  let S := z.seedFrame k P T
  let h := S.formulaOk ok v.up (solvent (Mode.Screen.ordinary k (w.rawAt k R.guarded)) log)
  let bal := z.recordBalance k P rest fallback T a σ v books
  let i := z.catalogInspection k Q (.var 0) (extend (extend σ))
  let eq : Proof hypotheses (.eq
      (S.form (extend σ) (solvent (w.ordinaryAtFrame k R.guarded) log))
      (S.form (extend σ) (solvent (Mode.Screen.ordinary k (w.rawAt k R.guarded)) log))) :=
    mapTwo .nodeCode (.refl _) (pairMove 3 (.refl _)
      (pairMove 3 (pairMove 3 i (.refl _)) (.refl _)))
  exact ⟨_,h,bal.row.cast eq⟩

def recordLedger : Supply (z.recordLayout k P rest fallback T a σ v) := by
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  let R := fullPorts k Q
  let log := z.seedLog k P rest fallback T a
  let ok := w.guardedFrame k R
  let S := z.seedFrame k P T
  let u := S.plugOk ok v.up (fun _ : Fin 1 => log)
  let good := (w.logFamily k).valid u
  let file := z.recordArchive k P rest fallback T a σ v books
  let e := w.logFormulaEq k R.guarded (extend σ) log (.refl answerBody)
  exact ⟨_,good,file.row.cast e⟩

def recordExtra :=
  [z.recordCash k P rest fallback T a σ v books,z.recordScreened k P rest fallback T a σ v,
    z.recordLedger k P rest fallback T a σ v books]

include h in
def recordLogMove :
    let M := modePorts k (launchPorts k P T.scan)
    let Q := firstPorts k P T
    let D := chosen (Ξ := localInputs) k z M rest fallback (.zero 2)
    let ν := (z.serviceSlot k Q).plug (recordSlots σ) (z.recordArguments k P rest fallback T a)
    Proof localInputs (.eq (Supply.lift (z.recordLedger k P rest fallback T a σ v books))
      (JournalExtension.book (ν 0 10) D.guard Admission.Verify.Issue.Journal.answerTable)) := by
  intro M Q D ν
  let w := z.catalogFields k Q
  let R := fullPorts k Q
  exact w.bookAcross k (z.seedFrame k P T) (w.guardedFrame k R)
    (extend σ) (z.recordFrameOk k P rest fallback T a σ v h)
    (z.seedLog k P rest fallback T a) D.valid (chosenGuard k z M rest fallback (.zero 2))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
