import TimeTravelZF.CertificateSessionMinimumSeedLaunchBaseData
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

open TreeScan.Travel.Agreement (WidthScan.valid)
open SeedInput (site)
open Inaccessible.Deduction.Permanent.Merge

attribute [local irreducible] Arithmetic.Certificate.term Arithmetic.Certificate.program
set_option maxHeartbeats 100000
def placement := Placement.part (.var (n := 29) 27) (.var 11) (.var 12)
def need : Formula 2 := Internal.lower (.var 0) (demand (.var 1))

structure Room (k : Nat) (S : Slot 2) : Prop where
  data : Slot.formulaPeak (pack k) < S.arity
  demand : Slot.formulaPeak need < S.arity
  placed : Slot.formulaPeak placement < S.arity

def capacity (k : Nat) : Capacity (Room k) := by derive_capacity

def staticRows {S : Slot 2} (G : Ambient hypotheses width) (cap : Room k S) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      (S.form (z.physicalSlots k) (pack k)) := by
  let rule := Template.Standard.applyFixed (withFormulaOk z k) G (dataProof k)
  exact transfer z k G cap.data (HistoryRow.apply (rule.history _) ((fixedFunds z k G).history _))

def placed {S : Slot 2} (G : Ambient hypotheses width) (cap : Room k S) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      (S.form (z.physicalSlots k) placement) := by
  let h := directValid (xs := fun _ : Fin 1 => z.physicalSlots k 0 12)
    (fun _ => (z.physicalValid k).valid 0 12)
  let t := Template.Standard.applyFixed h G (Placement.start (.var 0))
  exact (t.history _).cast (S.staticForm (z.physicalSlots k) placement cap.placed)

def demandCost : Proof [] (.imp (cost (demand Fuel.arg)) (Internal.lower (.var 2)
    (demand (.unary (.proj 0) (.var 1))))) := by
  let σ : Fin 1 → Term 4 := Fin.cases (.var 1) Fin.elim0
  have h := Inputs.Test.termEq (Δ := [cost (demand Fuel.arg)]) σ (demand Fuel.arg)
  simp only [demand,Fuel.arg,Placement.summary,fst,snd,Term.subst_unary,Term.subst] at h
  exact .impIntro (replaceBound (.refl _) h (.logical (.premise .zero)))

def demanded (fuel : Program 1) :=
  Internal.lower (.unary fuel (.var (n := 29) 20)) (demand (.var 12))

def rhs (d : Nat) : Fin 2 → Term 2 := Fin.cases (withFormula z k d 2)
    (Fin.cases (z.physicalSlots k d 12) Fin.elim0)

def initialDemand (G : Ambient hypotheses width) :
    HistoryRow (language k) hypotheses width (G.tail 0) (Pattern.form (rhs z k) need) := by
  let rule := Template.Standard.applyFixed (withFormulaOk z k) G demandCost
  exact HistoryRow.apply (rule.history (language k)) ((demandFunds z k G).history _)
def paidAgreement (w : Fields) (d : Nat) (i : Fin 2) :
    let σ := z.physicalSlots k
    let S := w.frame k P
    let φ : Fin 2 → Term 29 := Fin.cases (.unary (w.cost k P) (.var 20)) (Fin.cases (.var 12) Fin.elim0)
    Proof hypotheses (.eq (rhs z k d i) (S.plug σ φ d i)) := by
  dsimp only
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i
  · exact w.priceAgreement k (frameWidth k) P (z.physicalSlots k d) (.var 20)
  · exact .refl _

def funded (w : Fields) (G : Ambient hypotheses width) (cap : Room k (w.frame k P)) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      ((w.frame k P).form (z.physicalSlots k) (demanded (w.cost k P))) := by
  let σ := z.physicalSlots k
  let S := w.frame k P
  let φ : Fin 2 → Term 29 := Fin.cases (.unary (w.cost k P) (.var 20)) (Fin.cases (.var 12) Fin.elim0)
  let τ := rhs z k
  have h := initialDemand z k G
  have e := sameForm S τ (S.plug σ φ) (paidAgreement z k P w) need
  rw [S.plugForm] at e
  have r : need.subst φ = demanded (w.cost k P) := by
    unfold need demanded
    simp only [Internal.lower, demand, Placement.summary, fst, snd, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst]
    rfl
  rw [r] at e
  exact HistoryRow.cast (a := S.form τ need) (b := S.form σ (demanded (w.cost k P))) (HistoryRow.cast h (S.staticForm τ need cap.demand)) e

end LaunchBase

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
