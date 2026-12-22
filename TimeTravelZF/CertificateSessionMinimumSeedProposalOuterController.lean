import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterPoint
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
def graphCode (j : GraphOp) := atom (RawLeaf.graph j).code
def graphs : List GraphOp := [.trans,.edge,.cover,.left,.refl,.right,.coord]
def leafCodes (p : Program 1) :=
  [atom RawLeaf.supply.code, calculation .compute p, calculation .row p, atom (Receipt.key .nonzero p)]
def leavesWith (p : Program 1) (P : Program 2) :=
  extend (graphs.map graphCode) (extend (leafCodes p) P)
def controller (p : Program 1) (P : Program 2) := rulesWith (leavesWith p P)

theorem leaves (p : Program 1) (h : ∀ j : RawLeaf, ReadyFor k d Ξ j)
    (rest : Denies E k u fit Ξ L P Z) :
    Denies E k u fit Ξ L (leavesWith p P) Z := by
  refine fold _ ?_ (combine (plain (h .supply) supplySupport)
    (combine (calculate .compute p (h _)) (combine (calculate .row p (h _)) (combine (nonzero p) rest))))
  intro q mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  exact plain (h (.graph j)) (graphSupport j)

theorem allReady (extn : Indexed)
    (members : ∀ j : RawLeaf, j.branch k ∈ extn.entries k)
    (room : extraWidth (extn.entries k) ≤ d) :
    ∀ j : RawLeaf, ReadyFor k d (extras extn k) j := by
  intro j
  exact ⟨List.mem_map.mpr ⟨_,members j,rfl⟩,extraBound room _ (members j)⟩

theorem verify (p : Program 1) (extn : Indexed)
    (members : ∀ j : RawLeaf, j.branch k ∈ extn.entries k)
    (room : extraWidth (extn.entries k) ≤ d) (cap : Structural.required ≤ d)
    (rest : Denies E k u fit (extras extn k) L P Z) :
    Visit E k u fit (extras extn k) (controller p P) Z L :=
  visit (checkedRules cap (leaves p (allReady extn members room) rest))

def pass (p : Program 1) (h : Proof Δ (holds P s l)) :
    Proof Δ (holds (controller p P) s l) :=
  carries _ (carries _ (carries _ h))

def graphAt (p : Program 1) (P : Program 2) (z : Term n) (j : GraphOp)
    (h : Proof Δ ((RawLeaf.graph j).accepts l)) :
    Proof Δ (holds (controller p P) z l) := by
  apply carries (kinds.map test)
  have a := introAtom (RawLeaf.graph j).code z h
  cases j
  · exact left _ a
  · exact right _ (left _ a)
  · exact right _ (right _ (left _ a))
  · exact right _ (right _ (right _ (left _ a)))
  · exact right _ (right _ (right _ (right _ (left _ a))))
  · exact right _ (right _ (right _ (right _ (right _ (left _ a)))))
  · exact right _ (right _ (right _ (right _ (right _ (right _ (left _ a))))))

end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
