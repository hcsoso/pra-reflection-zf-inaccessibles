import TimeTravelZF.CertificateSessionMinimumSeedLaunchBasePrice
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

def data (k : Nat) (σ : Fin 29 → Term 4) :=
  let x := σ 12
  let w := σ 13
  let b := σ 1
  Formula.conj (Ordinary.entry b (depth x))
    (.conj (Env.live (Inaccessible.Deduction.Permanent.width k b) (Env.obj w))
    (.conj (.imp (Agreement.WidthScan.valid x .zero) (Agreement.WidthScan.valid x (size (Env.obj w))))
      (Internal.lower (σ 9) .one)))

def pack (k : Nat) : Formula 29 :=
  let σ := Term.var (n := 29)
  Formula.conj (Ordinary.entry (σ 1) (depth (σ 12)))
    (.conj (Env.live (Inaccessible.Deduction.Permanent.width k (σ 1)) (Env.obj (σ 13)))
    (.conj (.imp (Agreement.WidthScan.valid (σ 12) .zero)
      (Agreement.WidthScan.valid (σ 12) (size (Env.obj (σ 13)))))
      (Internal.lower (σ 9) .one)))

theorem packSub (σ : Fin 29 → Term 4) : (pack k).subst σ = data k σ := by
  unfold pack data
  (subst_history_rows Ordinary.entry Ordinary.need Ordinary.twice depth Placement.summary Env.live Env.obj Agreement.WidthScan.valid Agreement.WidthScan.run Agreement.WidthScan.key Env.peak size Inaccessible.Deduction.Permanent.width)
  rfl

def entryCost : Proof [cost Fuel.overhead] (Internal.lower (.var 2)
    (Ordinary.bump 5 (Ordinary.need (depth (.unary (.proj 0) (.var 1)))))) := by
  let σ : Fin 1 → Term 4 := Fin.cases (.var 1) Fin.elim0
  have h := Inputs.Test.termEq (Δ := [cost Fuel.overhead]) σ Fuel.overhead
  simp only [Fuel.overhead,Fuel.arg,Ordinary.bump,Ordinary.twice,depth,Placement.summary,
    fst,Term.subst_unary,Term.subst_binary,Term.subst] at h
  exact replaceBound (.refl _) h (.logical (.premise .zero))

def dataProof : Proof [] (.imp (cost Fuel.overhead) ((pack k).subst (baseVector k))) := by
  rw [packSub]
  let Δ := [cost Fuel.overhead]
  let g := site k
  let pol := Program.zero 3
  let x := Term.unary (.proj 0) (.var (n := 4) 1)
  let src := Mixed.now k pol g .zero
  let F := Launch.readRoot (Δ := Δ) k (.var 2) (.var 1)
  have eq := (Mixed.startEq (Δ := Δ) k pol g).eqTrans (Generate.zeroEq k (Command.compile k pol) g).symmEq
  have board := mapOne .rightCode (mapOne .leftCode (mapOne .leftCode eq))
  have ctl := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode board))
  have paid := ctl.eqTrans (Ordinary.seedControls k pol g)
  have need : Proof Δ (Internal.lower (Frame.fuel src.board) (Ordinary.need (depth x))) := by
    refine replaceBound (leftField paid).symmEq (.refl _) (withinNext ?_)
    refine replaceBound F.fuel.symmEq (.refl _) ?_
    exact withinPrev (withinPrev (withinPrev (withinPrev (withinPrev entryCost))))
  have len := ((mapOne Lists.size (emptyObjects (Δ := Δ))).eqTrans sizeNil).symmEq
  have ready := Proof.conjLeft (Mixed.beginSafe (Δ := Δ) k pol (.var 2) (.var 1))
  have live := (Inaccessible.Deduction.Permanent.Merge.Reserve.unpack (Proof.conjRight ready)).hj
  have env := Env.liveMap emptyObjects (Env.emptyLive
    (extendBound live (incBound (fitOfGap (zeroAdd _)))))
  have e := (Mixed.startEq (Δ := Δ) k pol g).eqTrans (Generate.seedEq _ _ _)
  have grade : Proof Δ (.eq src.grade (History.header g).budget) :=
    leftField (rightField (rightField (rightField e)))
  have room : Proof Δ (Internal.lower src.grade .one) :=
    replaceBound (grade.eqTrans F.budget).symmEq (.refl _) (incBound (fitOfGap (zeroAdd _)))
  exact .impIntro (.conjIntro (.conjIntro ((rightField paid).eqTrans F.pin) need)
    (.conjIntro env (.conjIntro (.impIntro (Agreement.WidthScan.change (.refl _)
      (PRA.under _ len) (.logical (.premise .zero)))) room)))

end LaunchBase

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
