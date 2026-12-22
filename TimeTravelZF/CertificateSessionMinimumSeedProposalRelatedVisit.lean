import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedStop
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedRule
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


def witnesses := RawBind.prependTo Indexed.complete
def localStock (k : Nat) (fit : Space d) :=
  witnesses.ban fit :: extras Indexed.complete k

theorem stocked (room : fitsMenu k d) (fit : Space d) :
    Ticket.Ready k d (localStock k fit) := by
  intro j m
  have a := ready room j m
  exact ⟨List.Mem.tail _ a.1,a.2⟩

theorem expanded (p : Program 1) (room : fitsMenu k d) (cap : Structural.required ≤ d)
    (rest : Denies E k U fit (localStock k fit) L P Z) :
    Visit E k U fit (localStock k fit) (menu p P) Z L := by
  have a := stocked room fit
  intro τ w
  refine visit (σ := τ) (w := w) (checkedRules cap (leaves p ?_ (fold (extraTests p) ?_ rest)))
  · exact fun j => a _ (Indexed.completeMem k _ (j.mem k))
  · intro q m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    exact j.denies p a

theorem enters (p : Program 1) (room : fitsMenu k d) (cap : Structural.required ≤ d)
    (rest : Denies E k U fit (localStock k fit) L P (Z.subst (Input.small X)))
    (support : Opening.Supports .number (menu p P) NumberLift.check)
    (ok : Proof hypotheses (TreeSyntax.ok U))
    (child : Proof hypotheses (Opening.good (menu p P) Z OpenCode.context (Evaluation.lower U))) :
    Joint.Stock.Coverage E k (TreeSyntax.guard U) fit (localStock k fit) L := by
  have plan := Opening.fullPlan p P support Z
    (show Proof hypotheses (Uniform.admissible (.var 0) (.var 1)) from .logical (.premise .zero))
  intro τ w
  exact Joint.Stock.cover (σ := τ) (w := w) E k U fit _ _ _ (projected plan ok child) (expanded p room cap rest)

end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
