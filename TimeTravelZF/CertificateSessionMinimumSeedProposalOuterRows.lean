import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterRaw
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

namespace Verify
open Indexed (W fetch)
open Quotation (arity payload children)
open Evaluation (raw quoted)
open SourceProgram.Checked (run ok runOk)
variable {a b c w g x y z : Term n}

def val (x : Term n) := SourceProgram.Checked.AllowanceRead.target (raw x)

def data (w g x p : Term n) := Formula.conj (ok x) (checked p w g (equals (SourceProgram.Checked.run x) (val x)))
def link (h : Proof Δ (data w g x p)) : Link Δ w g (SourceProgram.Checked.run x) (val x) :=
  ⟨runOk _ h.conjLeft,numeralOk _ _,_,h.conjRight⟩

def zeroRow (ctx : Proof Δ (envOk w g)) : Evaluation.quoted (Δ := Δ) w g nil := by
  let σ := slots (zeroCode (n := n)) zeroCode
  have h : ∀ j, Proof Δ (expression w (σ j)) :=
    Fin.cases (Assembly.literalOk _) (Fin.cases (Assembly.literalOk _) (fun i => Fin.elim0 i))
  let r := Quote.fixed ctx h (show Proof [] (.eq (.app (.zero 2) Term.var) .zero) from
    .equation (.zero _))
  exact (Quote.cast r (.refl _) (Quote.quoteZero.symmEq.eqTrans
    (mapOne Target.numerals base.symmEq))).row

open Template.Unfold (arity applyRead finish skip hit grow)
def unaryApp (f x : Term n) :
    Proof Δ (.eq (.binary Base.Equations.result (SourceProgram.Checked.run (PathCode.unary f x)) (.numeral 2))
      (appCode .one f (cons (SourceProgram.Checked.run x) .zero))) := by
  let u := PathCode.unary f x
  let w : Term n := .numeral 2
  let A : Term n := SourceProgram.Checked.args0
  have fn := Template.Unfold.symbol (Δ := Δ) w u A 2
  have e := MP.right fn
  have rest := MP.right e
  have m := (grow (Δ := Δ) w A x .zero).eqTrans
    (mapTwo .nodeCode (.refl _) (Template.Unfold.empty _ _))
  have row := (binaryComp Base.Equations.rows _ _ _ (MP.right rest)
    (pairAt (Template.Unfold.arity w u A 2) (Template.Unfold.vector w u A 2))).eqTrans m
  have out := applyRead (MP.left e) (MP.left rest) row
  exact finish (j := 2) (skip (by decide : 0 < 2) (skip (by decide : 1 < 2)
    (hit (MP.left fn) out)))

def incRow (ctx : Proof Δ (envOk w g)) (h : Proof Δ (data w g x p)) :
    Evaluation.quoted (Δ := Δ) w g (next x) := by
  let σ : Fin 1 → Term n := Fin.cases (SourceProgram.Checked.run x) Fin.elim0
  let τ : Fin 1 → Term n := Fin.cases (raw x) Fin.elim0
  have hx := (link h).left
  have hs := runOk w (SeedSymbols.callOne (fixedSymbol .succ) h.conjLeft)
  have l : Link Δ w g (SourceProgram.Checked.run (next x)) (Quote.call .succ σ) :=
    ⟨hs,appOne .succ hx,_,equationRow ctx hs (appOne .succ hx) (unaryApp _ _)⟩
  have e : ∀ i, Link Δ w g (σ i) (Quote.nums τ i) :=
    Fin.cases (link h) (fun j => Fin.elim0 j)
  let v := Quote.chain ctx l (Quote.chain ctx (Quote.replaceAll ctx .succ e) (Quote.successor ctx τ))
  exact (Quote.cast v (.refl _) (mapOne Target.numerals (successor x).symmEq)).row

def biRow (ctx : Proof Δ (envOk w g)) (f : Program 2)
    (h : Proof Δ (data w g x p)) (k : Proof Δ (data w g y q))
    (e : Proof Δ (.eq (raw (join f x y)) (.binary f (raw x) (raw y)))) :
    Evaluation.quoted (Δ := Δ) w g (join f x y) := by
  let σ := slots (SourceProgram.Checked.run x) (SourceProgram.Checked.run y)
  let τ := slots (raw x) (raw y)
  have l : Link Δ w g (SourceProgram.Checked.run (join f x y)) (Quote.call f σ) :=
    ⟨runOk _ (JournalCode.twoOk (fixedSymbol f) h.conjLeft k.conjLeft),
      appTwo f (link h).left (link k).left,SourceProgram.Checked.composeRow ctx f h.conjLeft k.conjLeft⟩
  have r : ∀ i, Link Δ w g (σ i) (Quote.nums τ i) :=
    Fin.cases (link h) (Fin.cases (link k) (fun j => Fin.elim0 j))
  let v := Quote.chain ctx l (Quote.chain ctx (Quote.replaceAll ctx f r) (Quote.compile f ctx τ))
  exact (Quote.cast v (.refl _) (mapOne Target.numerals e.symmEq)).row

end Verify
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer