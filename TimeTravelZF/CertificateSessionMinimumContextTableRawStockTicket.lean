import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterPoint
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockVisit
import TimeTravelZF.CertificateSessionMinimumContextTableRawStockPred
import TimeTravelZF.CertificateSessionMinimumContextTableMenuRawOrdinary
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open TreeScan
open Slot (compiled peak)
open ScannerCode (fixedP)
variable {n : Nat} {Δ : List (Formula n)} {S : Slot n}
variable {x y z : Term n} {p q r : Program 3}
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
set_option pp.maxSteps 180

open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open FixedLookup.NumberGate (truthAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.Prune (peel)
open FixedBook (full)
open Slot (registerNode registerContext)


open Dynamic.Session.PhysicalLaunch
open ProofPort (Stack statement stack)
open NumberSite.DynamicSite.Callback.MountedMenu (useBatch)
open MinimumFold.Pack (Expressible Frame)
open MinimumFold.Pack.ContextCode (Batch)
open Pattern (Slots)
open Uniform (hypotheses)
open Uniform.Fields.SeedScanner (Engines)
variable {F : Term 2 → Slot 2} {G : Term 2 → Term 2} {w : Term 2} {σ : Slots 2 31}
variable {L : HistoryInduction.Language} {d : Nat}


namespace Joint
open NumberSite.DynamicSite.Callback
open MountedMenu.Exclude (Facts AtBase)
variable {fit : Space d}


open MinimumFold.Pack
open ForEngine.Outer
open Template (HistoryRow)
namespace Stock
attribute [local irreducible] Arithmetic.Certificate.program
variable {T : Slot 2} {A : Formula 31} {Ξ : List (Formula 31)}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open MatrixDispatch
open MountedMenu.Raw (Indexed)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template.Standard (Admissible)

namespace RawLeaf
open PathFold.Packed
open ClaimCode.Path (fromEnv)
open SourceProgram.Checked.AllowanceRead (target)
open Structural (reg vector)
open ContextCode.Loop (X)
attribute [local irreducible] TreeScan.scan

variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d)
local notation "T₀" => ForEngine.frame E k d (TreeSyntax.guard u)
variable {Γ : List (Formula 2)} {W G₁ y : Term 2}



variable {E k u fit} {p : Term 2}


open Script.Scan Travel.Agreement.ProofTree.Depth
open TreeScan.Travel TreeScan.Travel.Inputs
variable {U : Term n}



inductive Ticket where
  | graph (j : GraphOp)
  | arithmetic (j : MatrixDispatch.Kind)
  | nonzero | split | bank | down
  | side (j : Side)
  | supply

namespace Ticket
open ChoiceCode (holds atom accept)

def condition (o : Ticket) (P : Program 1) (x : Term n) : Formula n :=
  match o with
  | .graph j => accept (RawLeaf.graph j).code x
  | .arithmetic j => .conj (accept (RawLeaf.arithmetic j).code x) (accept (Receipt.key (Receipt.tag j) P) x)
  | .nonzero => accept (Receipt.key .nonzero P) x
  | .split => .conj (accept (RawLeaf.gap .zero).code x) (accept (RawLeaf.gap .pred).code x)
  | .bank => accept (RawLeaf.down .bank).code x
  | .down => accept (RawLeaf.down .down).code x
  | .side j => .conj (accept j.leaf.code x) (accept (Side.key j) x)
  | .supply => accept RawLeaf.supply.code x

def test (o : Ticket) (P : Program 1) : Program 2 :=
  match o with
  | .graph j => atom (RawLeaf.graph j).code
  | .arithmetic j => ChoiceCode.both (RawLeaf.arithmetic j).code (Receipt.key (Receipt.tag j) P)
  | .nonzero => atom (Receipt.key .nonzero P)
  | .split => ChoiceCode.both (RawLeaf.gap .zero).code (RawLeaf.gap .pred).code
  | .bank => atom (RawLeaf.down .bank).code
  | .down => atom (RawLeaf.down .down).code
  | .side j => ChoiceCode.both j.leaf.code (Side.key j)
  | .supply => atom RawLeaf.supply.code

def give (o : Ticket) (P : Program 1) (z : Term n) (h : Proof Δ (o.condition P x)) :
    Proof Δ (holds (o.test P) z x) := by
  cases o with
  | graph j => exact ChoiceCode.introAtom (RawLeaf.graph j).code z h
  | arithmetic j => exact ChoiceCode.pack (RawLeaf.arithmetic j).code (Receipt.key (Receipt.tag j) P) z h.conjLeft h.conjRight
  | nonzero => exact ChoiceCode.introAtom (Receipt.key .nonzero P) z h
  | split => exact ChoiceCode.pack (RawLeaf.gap .zero).code (RawLeaf.gap .pred).code z h.conjLeft h.conjRight
  | bank => exact ChoiceCode.introAtom (RawLeaf.down .bank).code z h
  | down => exact ChoiceCode.introAtom (RawLeaf.down .down).code z h
  | side j => exact ChoiceCode.pack j.leaf.code (Side.key j) z h.conjLeft h.conjRight
  | supply => exact ChoiceCode.introAtom RawLeaf.supply.code z h

def take (o : Ticket) (P : Program 1) (h : Proof Δ (holds (o.test P) z x)) :
    Proof Δ (o.condition P x) := by
  cases o with
  | graph j => exact ChoiceCode.elimAtom (RawLeaf.graph j).code h
  | arithmetic j => exact ChoiceCode.unpack (RawLeaf.arithmetic j).code (Receipt.key (Receipt.tag j) P) h
  | nonzero => exact ChoiceCode.elimAtom (Receipt.key .nonzero P) h
  | split => exact ChoiceCode.unpack (RawLeaf.gap .zero).code (RawLeaf.gap .pred).code h
  | bank => exact ChoiceCode.elimAtom (RawLeaf.down .bank).code h
  | down => exact ChoiceCode.elimAtom (RawLeaf.down .down).code h
  | side j => exact ChoiceCode.unpack j.leaf.code (Side.key j) h
  | supply => exact ChoiceCode.elimAtom RawLeaf.supply.code h

def Ready (k d : Nat) (Ξ : List (Formula 31)) :=
  ∀ j ∈ Indexed.complete.entries k, (j.active (.var (n := 31) 0)).neg ∈ Ξ ∧
    Slot.formulaPeak (j.active (.var (n := 31) 0)).neg < d

theorem close (o : Ticket) (P : Program 1) (c : Point E k u fit L Γ σ W G₁ p)
    (bound : ∀ j ∈ Indexed.complete.entries k, Slot.formulaPeak (j.active (.var (n := 31) 0)).neg < d)
    (stock : ∀ j ∈ Indexed.complete.entries k, Nonempty (HistoryRow L Γ (W.subst (Input.small p)) G₁
      (entry T₀ σ p (j.active (.var 0)).neg)))
    (h : Proof Γ (o.condition P y)) :
    Nonempty (HistoryRow L Γ (W.subst (Input.small p)) G₁
      (Assembly.neg (equals (((T₀).expr (σ 0) (registerNode (.var 0))).subst (Input.small p))
        (target y)))) := by
  have old (j : RawLeaf) := Indexed.completeMem k _ (j.mem k)
  cases o with
  | graph j =>
    have m := old (.graph j)
    obtain ⟨ban⟩ := stock _ m
    exact ⟨c.plain (.graph j) (bound _ m) ban h (graphSupport j)⟩
  | arithmetic j =>
    have m := old (.arithmetic j)
    obtain ⟨ban⟩ := stock _ m
    exact ⟨c.arithmetic (P := P) j (bound _ m) ban h.conjLeft h.conjRight⟩
  | nonzero => exact ⟨c.nonzero (P := P) h⟩
  | split =>
    have m := old (.gap .zero)
    have n := old (.gap .pred)
    obtain ⟨b⟩ := stock _ m
    obtain ⟨a⟩ := stock _ n
    exact ⟨c.casesAt (bound _ m) b h.conjLeft (bound _ n) a h.conjRight⟩
  | bank =>
    have m := old (.down .bank)
    obtain ⟨ban⟩ := stock _ m
    exact ⟨c.plain (.down .bank) (bound _ m) ban h bankSupport⟩
  | down =>
    have m := Indexed.ledgerDownMem k
    obtain ⟨ban⟩ := stock _ m
    exact ⟨c.downAt (bound _ m) ban h⟩
  | side j =>
    have m := old j.leaf
    obtain ⟨ban⟩ := stock _ m
    exact ⟨c.side j (bound _ m) ban h.conjLeft ((j.reflects y).take h.conjRight)⟩
  | supply =>
    have m := old .supply
    obtain ⟨ban⟩ := stock _ m
    exact ⟨c.plain .supply (bound _ m) ban h supplySupport⟩

theorem denies {Z : Term 2} (o : Ticket) (P : Program 1) (ok : Ready k d Ξ) :
    ChoiceCode.Denies E k u fit Ξ L (o.test P) Z := by
  intro τ w g y Γ a hit
  obtain ⟨c⟩ := ChoiceCode.point a
  exact o.close P c (fun j m => (ok j m).2)
    (fun j m => a.stock _ (List.mem_append_right _ (List.mem_append_right _ (ok j m).1)))
    (o.take P hit)

end Ticket

end RawLeaf
end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
