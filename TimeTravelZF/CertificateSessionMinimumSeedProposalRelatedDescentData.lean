import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentCost
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenNumber
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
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


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}



open Descend (widthAt flag localCtx pos opp deny)
open TreeScan (present)
variable {P : Program 2} {atom binder : Term 3}

/-- The row witnesses in the current context are indexed from zero. -/
def rowTest : Program 2 :=
  Test.code (present (.var 1) (OpenCode.Part.rep (.var (n := 2) 0)))
def rows (k g : Term n) := Prefix.below rowTest k g

def parameters (k g : Term n) :=
  Formula.conj (NumberLift.canonical g) (.conj (present g (.unary AuxCode.least k)) (rows k g))

def dataAt (k x g a b : Term n) :=
  Formula.conj (Uniform.admissible k x)
    (.conj (parameters k g) (.conj (present g a) (present g (deny b))))

def data (s : Term n) :=
  let x := TupleCode.first s
  dataAt (widthAt s) x (localCtx s) (pos s x) (opp s x)

def valid (P : Program 2) (z s v : Term n) :=
  Formula.conj (TreeSyntax.ok v) (Opening.good P z (localCtx s) (Evaluation.lower v))

def Atomic (P : Program 2) (atom : Term 3) :=
  ∀ {n : Nat} {Δ : List (Formula n)} {s : Term n} (z : Term n),
    Proof Δ (data s) → Proof Δ (.eq (TupleCode.first (TupleCode.first s)) .zero) →
    Proof Δ (valid P z s (atom.subst (Scan.inputs s .zero .zero)))

def Binder (P : Program 2) (binder : Term 3) :=
  ∀ {n : Nat} {Δ : List (Formula n)} {s v : Term n} (z : Term n),
    Proof Δ (data s) → Proof Δ (.eq (TupleCode.first (TupleCode.first s)) (.numeral 3)) →
    Proof Δ (valid P z (Descend.nextEx s) v) →
    Proof Δ (valid P z s (binder.subst (Scan.inputs s v .zero)))

def legalCode : Program 2 := Test.code (data (.var (n := 2) 1))
def resultCode (P : Program 2) : Program 3 := Test.code (valid P (.var 0) (.var 1) (.var 2))

theorem dataFree (s : Term n) : QuantifierFree (data s) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _
theorem validFree (P : Program 2) (z s v : Term n) : QuantifierFree (valid P z s v) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

open Lowering
theorem dataSub (s : Term n) (σ : Fin n → Term m) : (data s).subst σ = data (s.subst σ) := by
  simp only [data,dataAt,parameters,rows,Prefix.below,Prefix.holds,nonzeroTerm,Formula.neg,
    Uniform.admissible,NumberLift.canonical,Opening.C,Evaluation.raw,AddressCode.pack,
    present,pos,opp,deny,Descend.view,Descend.reverseFlag,Traversal.choose,Descend.widthAt,Descend.flag,
    localCtx,TupleCode.first,rest,Formula.subst,cons,Term.subst_ternary,Term.subst_unary,
    Term.subst_binary,Term.subst_zero,Term.subst_one,numberSubst]
theorem validSub (P : Program 2) (z s v : Term n) (σ : Fin n → Term m) :
    (valid P z s v).subst σ = valid P (z.subst σ) (s.subst σ) (v.subst σ) := by
  simp only [valid,TreeSyntax.ok,Verify.Grammar.valid,Opening.good,nonzeroTerm,Formula.neg,
    TreeScan.ctx,TreeScan.fields,Script.Scan.hd,Opening.C,Evaluation.raw,Evaluation.lower,localCtx,rest,AddressCode.pack,
    Route.holds,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero]

def driver (P : Program 2) (atom binder : Term 3) : Driver where
  f := (Descend.machine atom binder).parts.rules
  rank := tailP
  legal := legalCode
  result := resultCode P

def allow (atom binder : Term 3) (P : Program 2) (z : Term n) (h : Proof Δ (data s)) :
    Proof Δ ((driver P atom binder).active z s) := by
  apply (Test.correct (slots z s) (dataFree (.var 1))).give
  rw [dataSub]
  exact h
def recover (h : Proof Δ ((driver P atom binder).active z s)) : Proof Δ (data s) := by
  have e := (Test.correct (slots z s) (dataFree (.var 1))).take h
  rw [dataSub] at e
  exact e
def give (atom binder : Term 3) (h : Proof Δ (valid P z s v)) :
    Proof Δ ((driver P atom binder).valid z s v) := by
  apply (Test.correct (Scan.inputs z s v) (validFree P (.var 0) (.var 1) (.var 2))).give
  rw [validSub]
  exact h
def take (h : Proof Δ ((driver P atom binder).valid z s v)) : Proof Δ (valid P z s v) := by
  have e := (Test.correct (Scan.inputs z s v) (validFree P (.var 0) (.var 1) (.var 2))).take h
  rw [validSub] at e
  exact e
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer