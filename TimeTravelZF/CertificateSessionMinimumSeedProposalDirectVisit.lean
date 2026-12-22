import TimeTravelZF.CertificateSessionMinimumSeedProposalDirectLaunch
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


open FixedLookup.NumberGate (off)
open NumberSite.DynamicSite.Callback.MountedMenu.Root (frontGate)
open Joint.Stock
variable {x : Term n}
namespace Front
def test (o : Program 2) := atom (DirectGate.code o)
def fits (o : Program 2) (d : Nat) := Slot.formulaPeak (off o (.var (n := 31) 0)) < d

def give (o : Program 2) (z : Term n) (a : Proof Δ (.eq (.binary o x (TreeScan.ctx x)) .one)) :
    Proof Δ (holds (test o) z x) :=
  introAtom _ z ((DirectGate.reflects o x).give a)

theorem denies (o : Program 2) (cap : fits o d) (mem : off o (.var 0) ∈ Ξ) :
    Denies E k U fit Ξ L (test o) Z := by
  intro τ w g y Γ h ok
  obtain ⟨launch⟩ := h.stock (Bridge.source (scannerAt fit) (.var 0))
    (List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  obtain ⟨no⟩ := h.stock _ (List.mem_append_right _ (List.mem_append_right _ mem))
  exact ⟨DirectGate.miss E k U fit o X h.valid h.src h.env cap launch no (elimAtom _ ok)⟩

def tests (k : Nat) (P : Program 2) :=
  join (test (frontGate k true)) (join (test (frontGate k false)) P)
def programAt (k : Nat) (p : Program 1) (P : Program 2) := extended p (tests k P)

theorem expanded (p : Program 1) (a : Ticket.Ready k d Ξ) (cap : Structural.required ≤ d)
    (rest : Denies E k U fit Ξ L P Z) :
    Visit E k U fit Ξ (menu p P) Z L := by
  intro τ w
  refine visit (σ := τ) (w := w) (checkedRules cap (leaves p ?_ (fold (extraTests p) ?_ rest)))
  · exact fun j => a _ (Indexed.completeMem k _ (j.mem k))
  · intro q m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    exact j.denies p a


theorem covered (p : Program 1) (tickets : Ticket.Ready k d Ξ)
    (cap : Structural.required ≤ d) (num : RawNumber.width ≤ d)
    (raw : off (RawBind.siteKey (scannerAt fit)) (.var 0) ∈ Ξ)
    (size : ∀ j, fits (frontGate k j) d) (keys : ∀ j, off (frontGate k j) (.var 0) ∈ Ξ)
    (rest : Denies E k U fit Ξ L P (Z.subst (Input.small X)))
    (ok : Proof hypotheses (TreeSyntax.ok U))
    (child : Proof hypotheses (Opening.good (programAt k p P) Z OpenCode.context (Evaluation.lower U))) :
    Joint.Stock.Coverage E k (TreeSyntax.guard U) fit Ξ L := by
  have h : Denies E k U fit Ξ L (join RawNumber.test (tests k P)) (Z.subst (Input.small X)) := combine (RawNumber.denies num raw)
    (combine (denies _ (size true) (keys true)) (combine (denies _ (size false) (keys false)) rest))
  have support : Opening.Supports .number (programAt k p P) NumberLift.check :=
    RawNumber.supports (fun z a => Opening.admitRule p _ z a) (fun a => send p (left _ a))
  have plan := Opening.fullPlan p (join RawNumber.test (tests k P)) support Z
    (show Proof hypotheses (Uniform.admissible (.var 0) (.var 1)) from .logical (.premise .zero))
  intro τ w
  exact Joint.Stock.cover (σ := τ) (w := w) E k U fit _ _ _
    (projected plan ok child) (expanded p tickets cap h)

end Front

end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
