import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterMenu
import TimeTravelZF.CertificateSessionMinimumContextTableRawStockPoint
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

def atom (f : Program 3) : Program 2 := f.apply₃ (.proj 1) (.zero 2) (.zero 2)
def accept (f : Program 3) (y : Term n) := Formula.eq (.ternary f y .zero .zero) .one
def atomEq (f : Program 3) (z y : Term n) :
    Proof Δ (.eq (.binary (atom f) z y) (.ternary f y .zero .zero)) :=
  ternaryComp f _ _ _ (slots z y) (.equation (.proj 1 _)) (.equation (.zero _)) (.equation (.zero _))

def introAtom (f : Program 3) (z : Term n) (h : Proof Δ (accept f l)) :
    Proof Δ (holds (atom f) z l) := (atomEq _ _ _).eqTrans h

def elimAtom (f : Program 3) (h : Proof Δ (holds (atom f) s l)) :
    Proof Δ (accept f l) := (atomEq _ _ _).symmEq.eqTrans h

theorem point (h : AtNode E k u fit Ξ σ W G Y L Γ) :
    Nonempty (Point E k u fit L Γ σ W G X) := by
  obtain ⟨launch⟩ := h.stock (Bridge.source (scannerAt fit) (.var 0))
    (List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  obtain ⟨truth⟩ := h.stock (truthAt (.var 0))
    (List.mem_append_left _ (List.Mem.tail _ (List.Mem.head _)))
  exact ⟨h.valid,h.src,h.env,launch,truth⟩

def ReadyFor (k d : Nat) (Ξ : List (Formula 31)) (o : RawLeaf) :=
  ((o.branch k).active (.var (n := 31) 0)).neg ∈ Ξ ∧
    Slot.formulaPeak ((o.branch k).active (.var (n := 31) 0)).neg < d

theorem plain (h : ReadyFor k d Ξ o)
    (triv : Proof [] (o.support (.var (n := 4) 1) (.var 0))) :
    Denies E k u fit Ξ L (atom o.code) Z := by
  intro τ w g y Γ a hit
  obtain ⟨c⟩ := point a
  obtain ⟨ban⟩ := a.stock _ (List.mem_append_right _ (List.mem_append_right _ h.1))
  exact ⟨c.plain o h.2 ban (elimAtom _ hit) triv⟩

def both (a b : Program 3) : Program 2 :=
  Test.code (Formula.conj (accept a (.var 1)) (accept b (.var 1)))

theorem bothEq (a b : Program 3) (z y : Term n) :
    (Formula.conj (accept a (.var (n := 2) 1)) (accept b (.var 1))).subst (slots z y) =
      .conj (accept a y) (accept b y) := by
  simp only [accept,Formula.subst,Term.subst_ternary,Term.subst_zero,Term.subst_one,Term.subst]
  rfl

def pack (a b : Program 3) (z : Term n) (h : Proof Δ (accept a l)) (e : Proof Δ (accept b l)) :
    Proof Δ (holds (both a b) z l) := by
  have v := h.conjIntro e
  rw [← bothEq a b z] at v
  exact (Test.correct _ (.conj (.eq _ _) (.eq _ _))).give v

def unpack (a b : Program 3) (h : Proof Δ (holds (both a b) s l)) :
    Proof Δ (.conj (accept a l) (accept b l)) := by
  rw [← bothEq a b s]
  exact (Test.correct _ (.conj (.eq _ _) (.eq _ _))).take h

open Dynamic.Session.PhysicalLaunch

def calculation (j : MatrixDispatch.Kind) (p : Program 1) :=
  both (RawLeaf.arithmetic j).code (Receipt.key (Receipt.tag j) p)

theorem calculate (j : MatrixDispatch.Kind) (p : Program 1)
    (h : ReadyFor k d Ξ (.arithmetic j)) : Denies E k u fit Ξ L (calculation j p) Z := by
  intro τ w g y Γ a hit
  obtain ⟨c⟩ := point a
  obtain ⟨ban⟩ := a.stock _ (List.mem_append_right _ (List.mem_append_right _ h.1))
  have ok := unpack _ _ hit
  exact ⟨c.arithmetic j h.2 ban ok.conjLeft ok.conjRight⟩

theorem nonzero (p : Program 1) : Denies E k u fit Ξ L (atom (Receipt.key .nonzero p)) Z := by
  intro τ w g y Γ a hit
  obtain ⟨c⟩ := point a
  exact ⟨c.nonzero (elimAtom _ hit)⟩

end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
