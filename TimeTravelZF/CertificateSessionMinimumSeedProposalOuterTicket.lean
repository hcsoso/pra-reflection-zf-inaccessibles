import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterInstalled
import TimeTravelZF.CertificateSessionMinimumContextTableRawStockTicket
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


/-- Separate the residual tests from the arithmetic and graph block.
The downward ticket uses the stronger ledger rule at the very same node. -/
def residual : List Ticket := [.split,.bank,.down,.side .up,.side .make,.side .read]

def extraTests (p : Program 1) := residual.map (fun j => j.test p)
def menu (p : Program 1) (P : Program 2) := controller p (extend (extraTests p) P)

def send (p : Program 1) (h : Proof Δ (holds P s l)) :
    Proof Δ (holds (menu p P) s l) :=
  pass p (carries _ h)

def issue (p : Program 1) (P : Program 2) (z : Term n) (j : Ticket)
    (h : Proof Δ (j.condition p l)) : Proof Δ (holds (menu p P) z l) := by
  have a := j.give p z h
  cases j with
  | graph j => exact graphAt p _ z j h
  | supply => exact carries (kinds.map test) (carries (graphs.map graphCode) (left _ a))
  | arithmetic j =>
    apply carries (kinds.map test)
    apply carries (graphs.map graphCode)
    cases j with
    | compute => exact right _ (left _ a)
    | row => exact right _ (right _ (left _ a))
  | nonzero =>
    exact carries (kinds.map test) (carries (graphs.map graphCode)
      (right _ (right _ (right _ (left _ a)))))
  | split => exact pass p (left _ a)
  | bank => exact pass p (right _ (left _ a))
  | down => exact pass p (right _ (right _ (left _ a)))
  | side j =>
    apply pass p
    cases j with
    | up => exact right _ (right _ (right _ (left _ a)))
    | make => exact right _ (right _ (right _ (right _ (left _ a))))
    | read => exact right _ (right _ (right _ (right _ (right _ (left _ a)))))

def fitsMenu (k d : Nat) := extraWidth (Indexed.complete.entries k) ≤ d

theorem ready (room : fitsMenu k d) : Ticket.Ready k d (extras Indexed.complete k) := by
  intro j m
  exact ⟨List.mem_map.mpr ⟨j,m,rfl⟩,extraBound room j m⟩

theorem withTickets (p : Program 1) (room : fitsMenu k d)
    (rest : Denies E k U fit (extras Indexed.complete k) L P Z) :
    Denies E k U fit (extras Indexed.complete k) L (extend (extraTests p) P) Z := by
  refine fold _ ?_ rest
  intro q m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  exact j.denies p (ready room)

theorem assembledMenu (p : Program 1)
    (room : fitsMenu k d) (cap : Structural.required ≤ d)
    (rest : Denies E k U fit (extras Indexed.complete k) L P (Z.subst (Input.small X)))
    (S : Opening.Plan (menu p P) hypotheses Z)
    (ok : Proof hypotheses (TreeSyntax.ok U))
    (child : Proof hypotheses (Opening.good (menu p P) Z OpenCode.context (Evaluation.lower U))) :
    Joint.Stock.Coverage E k (TreeSyntax.guard U) fit (extras Indexed.complete k) L :=
  installed p Indexed.complete (fun j => Indexed.completeMem k _ (j.mem k)) room cap
    (withTickets p room rest) S ok child

end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
