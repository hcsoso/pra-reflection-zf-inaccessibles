import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterController
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenAssemble
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open Slot (registerNode)
open HistoryInduction
namespace ChoiceCode
attribute [local irreducible] Arithmetic.Certificate.program
variable {R S : Program 2} {s l j : Term n}


open Joint.Stock (Visit Rows input premises entry)
open TreeSyntax (treeAt)
open Structural (Kind)
variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d) (Ξ : List (Formula 31))
variable {σ : Slots 2 31} {W G Y Z : Term 2}
local notation "T₀" => ForEngine.frame E k d (TreeSyntax.guard u)

variable {E k u fit Ξ}
variable {P Q : Program 2}

open FixedLookup.NumberGate (truthAt)
open Joint.Stock (RawLeaf)
open Joint.Stock.RawLeaf
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric

variable {o : RawLeaf}

open Dynamic.Session.PhysicalLaunch
open MatrixDispatch (GraphOp)
open NumberSite.DynamicSite.Callback.MountedMenu.Raw (Indexed)
open MinimumFold.Pack.Physical.Setup.Restricted.WithStock (extras)
open MinimumFold.Pack.Physical.Setup.Restricted.Extended (extraWidth extraBound)

open Inaccessible.Induction
open Aux.Replay
variable {U : Term 2} {p₀ : Program 1}

def projected (S : Opening.Plan P hypotheses Z)
    (ok : Proof hypotheses (TreeSyntax.ok U))
    (child : Proof hypotheses (Opening.good P Z OpenCode.context (Evaluation.lower U)))
    (source : Proof Γ (MinimumFold.Pack.ContextCode.source.subst (Input.small X))) :
    Proof Γ (Route.holds P (Z.subst (Input.small X)) (treeAt U)) := by
  have g : Proof hypotheses (.eq (TreeSyntax.guard U) U) := RootCode.yes _ _ ok
  have c := Opening.trans (.refl _) (mapOne lowerCode
    (mapTwo (Indexed.scan Quotation.step) g (.refl .zero))) child
  have assembled := Opening.holds S (TreeSyntax.guarded U) c
  have w := TreeSyntax.recognized (TreeSyntax.assemble (TreeSyntax.guarded (Δ := hypotheses) U))
  have t : Proof hypotheses (.eq (address (TreeSyntax.guard U)) (OpenCode.assemble (TreeSyntax.guard U))) :=
    RootCode.yes _ _ w
  have a := (mapTwo (Route.test P) (.refl Z) (mapOne lowerCode
    (mapTwo (Indexed.scan Quotation.step) t (.refl .zero)))).eqTrans assembled
  have r := Input.project a X source
  simp only [Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero] at r
  exact r

theorem installed (p : Program 1) (extn : Indexed)
    (members : ∀ j : RawLeaf, j.branch k ∈ extn.entries k)
    (room : extraWidth (extn.entries k) ≤ d) (cap : Structural.required ≤ d)
    (rest : Denies E k U fit (extras extn k) L P (Z.subst (Input.small X)))
    (S : Opening.Plan (controller p P) hypotheses Z)
    (ok : Proof hypotheses (TreeSyntax.ok U))
    (child : Proof hypotheses (Opening.good (controller p P) Z OpenCode.context (Evaluation.lower U))) :
    Joint.Stock.Coverage E k (TreeSyntax.guard U) fit (extras extn k) L :=
  Joint.Stock.cover E k U fit _ _ _ (projected S ok child) (verify p extn members room cap rest)

end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
