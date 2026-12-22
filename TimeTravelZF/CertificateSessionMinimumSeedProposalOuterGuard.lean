import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterAssemble
import TimeTravelZF.CertificateSessionMinimumStandard
import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteCompile
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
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

namespace TreeSyntax
open Aux Aux.Replay
open Source.Quote (lit mk num form op addr)
open Lowering (cellP)
def correct (p : Program 2) := Nonempty (Proof (n := 0) [] (ok (.numeral (program p))))

theorem literal (j : Nat) : correct (Source.Quote.lit j) := ⟨Verify.Grammar.fixedLit j⟩
theorem nodeApp {a b : Program 2} (l : correct a) (r : correct b) :
    correct (nodeCode.apply₂ a b) := by
  obtain ⟨h⟩ := l
  obtain ⟨k⟩ := r
  exact ⟨Verify.Grammar.fixedJoin false a b h k⟩

theorem pairApp {a b : Program 2} (l : correct a) (r : correct b) :
    correct (pairCode.apply₂ a b) := by
  obtain ⟨h⟩ := l
  obtain ⟨k⟩ := r
  exact ⟨Verify.Grammar.fixedJoin true a b h k⟩

theorem tagged {a : Program 2} (i : Nat) (h : correct a) :
    correct (Lowering.fixed i a) := nodeApp (literal i) h

theorem tuple {a b : Program 2} (ha : correct a) (hb : correct b) :
    correct (mk a b) := pairApp ha hb

theorem pureFormula (A : ZF.Formula) : correct (fixedZF 2 A) := by
  induction A with
  | eq i j => exact nodeApp (literal 0) (pairApp (literal i) (literal j))
  | mem i j => exact nodeApp (literal 1) (pairApp (literal i) (literal j))
  | neg A ih => exact nodeApp (literal 2) ih
  | conj A B ha hb => exact nodeApp (literal 3) (pairApp ha hb)
  | ex A ih => exact nodeApp (literal 4) ih

theorem numShape (i : Num) : correct (num i) := by
  induction i <;> rw [num] <;> with_reducible apply tagged <;>
    with_reducible first | assumption | exact literal _ | apply tuple <;> assumption

theorem formula (A : F) : correct (form A) := by
  induction A <;> rw [form] <;> apply tagged <;>
    with_reducible first
    | assumption
    | exact literal _
    | apply tuple <;> first | assumption | exact literal _ | exact numShape _

theorem context (Γ : Ctx) : correct (Source.Quote.contextP Γ) := by
  induction Γ with
  | nil => exact literal _
  | cons A Γ ih => exact nodeApp (formula A) ih

theorem instrShape (t : Tree) : correct (op t) := by
  cases t <;> rw [op] <;> apply tagged
  all_goals
    with_reducible repeat' first
      | apply tuple
      | exact literal _
      | exact formula _
      | exact numShape _
      | exact pureFormula _
      | exact context _

theorem cell (i : Nat) (t : Tree) (Γ : Ctx) {a b : Program 2}
    (l : correct a) (r : correct b) :
    correct (cellP i (op t) (Source.Quote.contextP Γ) a b) :=
  nodeApp (pairApp (literal i) (pairApp (instrShape t) (context Γ))) (pairApp l r)

theorem tree (t : Tree) (Γ : Ctx) : correct (addr t Γ) := by
  have z := literal 0
  induction t generalizing Γ <;> simp only [addr,cell, *]


def parser := Indexed.scan Verify.Grammar.step
def guard (x : Term n) := RootCode.guardTerm (.binary parser x .zero) x Verify.nil

def guarded (x : Term n) : Proof Δ (ok (guard x)) := by
  refine Orient.split (ok x) ?_ ?_
  · exact Verify.Grammar.move (RootCode.yes _ _ (.logical (.premise .zero))) (.logical (.premise .zero))
  · exact Verify.Grammar.move (RootCode.no _ _ (.logical (.premise .zero))) Verify.Grammar.zero

theorem accepts {p : Program 2} (h : correct p) :
    parser.eval (two (program p) 0) = 1 := by
  obtain ⟨d⟩ := h
  have e := Pattern.Standard.sound d Fin.elim0 (by intro A i; cases i)
  change Pattern.eval Fin.elim0 (.binary parser (.numeral (program p)) .zero) = 1 at e
  rw [TupleCode.binaryEval,Pattern.numeralEval] at e
  exact e

theorem sound (ρ : Fin n → Nat) {x : Term n} {p : Program 2} (h : correct p)
    (hx : Pattern.eval ρ x = program p) : Pattern.eval ρ (guard x) = program p := by
  have e : Pattern.eval ρ (.binary parser x .zero) = 1 := by
    rw [TupleCode.binaryEval,hx]
    exact accepts h
  exact (RootCode.guarded _ _ _ e).trans hx

theorem reads {u : Term 2} (h : Reads u) : Reads (guard u) :=
  fun m A ok data hl ho hn => sound _ (tree _ _) (h m A ok data hl ho hn)

end TreeSyntax
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer