import TimeTravelZF.CertificateSessionMinimumSeedLaunchBaseAvailable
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
set_option maxHeartbeats 2700000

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

open JournalExtension
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)
open FamilyCode (presence)
open Slot (formulaPeak)
open TreeScan.Travel (mem)
open Template (Row pairMove)
open Inaccessible.Induction (Stored.valid Stored.check)
open ClaimCode.Path (shiftEnv)
open Template (extendShift)
open ClaimCode.Path.ArithmeticRead (directValid)

namespace LaunchBase
variable {w g m p y : Term 2}


open Inaccessible.Induction
open TreeScan.Travel.Inputs TreeScan.Travel.Inputs.Archive
open TreeScan TreeScan.Travel
open Dynamic.Session (searchSchema searchSmall searchLog)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf fieldsAt)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open History History.Generate Command.Launch
open TreeScan.Travel.Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open Dynamic.Session.PriceFloor (priceRow)

open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Ambient)
open History.Generate.Command
open Launch.BankSeed.Numerals.Batch
open Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth

open Dynamic Dynamic.Session Dynamic.Session.Seed
open Loaded.ArithmeticSeed
open TreeScan.Travel.Reindex (emptyFrame)

open SeedInput (withFormula withFormulaOk)

open TreeScan.Travel.Funding (depth demand)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
open Stopping Script.Scan
open History
open SourceProgram.Checked.NumeralOrder (bound)
open SourceProgram.Checked.AllowanceRead (call)
open Admission.Verify.Ceiling (callEq partAt chain)
open Loaded.Permit.Collect.Shared.Reentry (variableSite)

def cost (t : Term 1) : Formula 4 :=
  Internal.lower (.var 2) (.unary (Inputs.Test.term t) (.var 1))

def changeCost {r v t : Term 2} (eq : Proof hypotheses (.eq r v)) :
    Proof hypotheses (.eq (bound t r) (bound t v)) :=
  pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode eq (mapTwo .nodeCode
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
        (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode eq (.refl _))))))
      (.refl _)))))) (.refl _)

def component (G : Ambient hypotheses width) (t : Term 1)
    (r : Template.Row hypotheses width (G.tail 0)
      (bound (withFormula z k 0 2) (call (.binary (Target.c (Fuel.quote t)) (.var 0) (.var 1))
        (withFormula z k 0 1)))) :
    Template.Row hypotheses width (G.tail 0) (Pattern.form (withFormula z k) (cost t)) := by
  let e := constantAt (Δ := hypotheses) (Fuel.quote t) (Scan.slots (.var 0) (.var 1))
  exact r.cast (changeCost (callEq e _))

def fixedFunds (G : Ambient hypotheses width) :
    Template.Row hypotheses width (G.tail 0) (Pattern.form (withFormula z k) (cost Fuel.overhead)) := by
  have hr := (withFormulaOk z k).valid 0 1
  let a := Term.var (n := 2) 0
  let b := Term.var (n := 2) 1
  have l := Fuel.fixedOk (Δ := hypotheses) Fuel.overhead a b
  have m := Fuel.fixedOk (Δ := hypotheses) (demand Fuel.arg) a b
  have h := Fuel.allowanceOk (Δ := hypotheses) a b
  have t := Fuel.fixedOk (Δ := hypotheses) (Fuel.fixed k) a b
  have inner := Fuel.addOk m h
  have mid := Fuel.addOk inner t
  exact component z k G _ (partAt (G.valid 0) hr l mid false)

def demandFunds (G : Ambient hypotheses width) :
    Template.Row hypotheses width (G.tail 0)
      (Pattern.form (withFormula z k) (cost (demand Fuel.arg))) := by
  have hr := (withFormulaOk z k).valid 0 1
  let a := Term.var (n := 2) 0
  let b := Term.var (n := 2) 1
  have l := Fuel.fixedOk (Δ := hypotheses) Fuel.overhead a b
  have m := Fuel.fixedOk (Δ := hypotheses) (demand Fuel.arg) a b
  have h := Fuel.allowanceOk (Δ := hypotheses) a b
  have t := Fuel.fixedOk (Δ := hypotheses) (Fuel.fixed k) a b
  have inner := Fuel.addOk m h
  have mid := Fuel.addOk inner t
  let ctx := G.valid 0
  let lo := partAt ctx hr m h false
  let side := partAt ctx hr inner t false
  let outer := partAt ctx hr l mid true
  let short := chain ctx (Admission.Verify.callOk mid hr) (Admission.Verify.callOk inner hr)
    (Admission.Verify.callOk m hr) side lo
  exact component z k G _ (chain ctx (Admission.Verify.callOk (Fuel.addOk l mid) hr)
    (Admission.Verify.callOk mid hr) (Admission.Verify.callOk m hr) outer short)

end LaunchBase

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
