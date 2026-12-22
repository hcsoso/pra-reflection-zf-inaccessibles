import TimeTravelZF.CertificateSessionMinimumRootVector
import TimeTravelZF.CertificateSessionMinimumSeedLaunchBaseHeader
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

open SeedInput

def plan (k : Nat) : Fin 10 → Term 4 :=
  Fin.cases (firstArgs k (.var 2) (.var 1)) (Fin.cases (.var 1)
    (Fin.cases (.var 2) (Fin.cases (.var 3) (design k))))

def baseVector (k : Nat) :=
  let g := site k
  SeedInput.vector k (.zero 3) g (.var 1) (.var 3)
    (firstArgs k (.var 2) (.var 1)) (.unary (.proj 0) (.var 1))
    ((SeedInput.prior k g).append k g (.var 0))

theorem fill (i : Fin 29) : (layout k i).subst (plan k) = baseVector k i := by
  unfold layout baseVector SeedInput.vector
  rw [lookupSub]
  simp only [List.map_cons,List.map_nil,labelsSub,blanksSub,emptySub,
    Mixed.now,History.Generate.decode,Mixed.reg,fst,snd,chargedSub,
    Term.subst_unary,Term.subst_binary,Term.subst_zero,Restart.Cutoff.rootSub]
  simp only [History.header, fst, snd, Term.subst_unary,Restart.Cutoff.rootSub]
  rfl

theorem headSlots :
    SeedInput.join (z.startSlots k) (z.rootSlots k) = Pattern.plug (withFormula z k) (plan k) := by
  funext d i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ ?_))) i
  · let F := firstArgs k (.var (n := 2) 0) (.var 1)
    let l : Fin 2 → Term 3 := Fin.cases (.var 1) (Fin.cases (.var 0) Fin.elim0)
    let r : Fin 2 → Term 4 := Fin.cases (.var 2) (Fin.cases (.var 1) Fin.elim0)
    have a : firstArgs k (.var 1) (.var 0) = F.subst l := (firstSub k l (.var 0) (.var 1)).symm
    have b : firstArgs k (.var 2) (.var 1) = F.subst r := (firstSub k r (.var 0) (.var 1)).symm
    change Pattern.expr (z.initialSlots k d) (firstArgs k (.var 1) (.var 0)) =
      Pattern.expr (withFormula z k d) (firstArgs k (.var 2) (.var 1))
    rw [a,b,exprSub,exprSub]
    apply congrArg (fun σ => Pattern.expr σ F)
    funext j
    exact Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)) j
  all_goals first | rfl | intro i; rfl

theorem physical :
    z.physicalSlots k = Pattern.plug (withFormula z k) (baseVector k) := by
  change Pattern.plug (SeedInput.join (z.startSlots k) (z.rootSlots k)) (layout k) = _
  rw [headSlots]
  funext d i
  exact (exprSub (withFormula z k d) (plan k) (layout k i)).symm.trans
    (congrArg (Pattern.expr (withFormula z k d)) (fill k i))

end LaunchBase

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
