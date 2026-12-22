import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterGrammar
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

namespace Grammar
open Script.Scan (liveEq)
def replace (f : Program 2) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (read f x) (read f y)) := by
  have k := mapTwo .pairCode e (mapTwo .add e (mapTwo .add e (.refl .zero)))
  refine Proof.replaceArgs (.refl _) ?_
  exact Fin.cases k (Fin.cases (mapOne (table step) k) (fun i => Fin.elim0 i))

variable (P : Program 2)
def law (x z : Term n) := Formula.imp (valid x) (.eq (.binary P x z) .one)
def induction := Descent.normalize (Test.code (law P (.var 0) (.var 1)))
theorem subst (x z : Term n) :
    (law P (.var 0) (.var 1)).subst (slots x z) = law P x z := by
  simp only [law,valid,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst_zero,Term.subst]
  rfl

def give (h : Proof Δ (law P x z)) : Proof Δ (Prefix.holds (induction P) x z) := by
  rw [← subst] at h
  exact Descent.give ((Test.correct _ (.imp (.eq _ _) (.eq _ _))).give h)
def take (h : Proof Δ (Prefix.holds (induction P) x z)) : Proof Δ (law P x z) := by
  rw [← subst]
  exact (Test.correct _ (.imp (.eq _ _) (.eq _ _))).take (Descent.take h)

structure Closed where
  zero : ∀ {n : Nat} {Δ : List (Formula n)} (z : Term n),
    Proof Δ (.eq (.binary P nil z) .one)
  one : ∀ {n : Nat} {Δ : List (Formula n)} {x z : Term n},
    Proof Δ (.eq (.binary P x z) .one) → Proof Δ (.eq (.binary P (next x) z) .one)
  both : ∀ {n : Nat} {Δ : List (Formula n)} {x y z : Term n} (b : Bool),
    Proof Δ (.eq (.binary P x z) .one) → Proof Δ (.eq (.binary P y z) .one) →
    Proof Δ (.eq (.binary P (join (gate b) x y) z) .one)

def single (C : Closed P) (v : Proof Δ (Prefix.below (induction P) t z))
    (e : Proof Δ (.eq t (next x))) (r : Proof Δ (.eq (read Quotation.left t) .one)) :
    Proof Δ (.eq (.binary P t z) .one) := by
  have a : Proof Δ (valid x) := (priorLeft step x .zero .one (.numeral (program .succ)) .zero).symmEq.eqTrans
    ((replace _ e.symmEq).eqTrans r)
  have h := liveEq (mapTwo (Prefix.before _) e (.refl _)) v
  have l : Proof Δ (lower (next x) (.unary .succ x)) :=
    withinOf ((addComm _ _).eqTrans (MP.descend (nodeRightGap _ _)
      (MP.descend (nodeRightGap _ _) (MP.descend (nodeRightGap _ _) (nodeGap _ _)))).symmEq)
  exact (mapTwo P e (.refl _)).eqTrans (C.one ((take P (Prefix.get _ h l)).impElim a))

def double (C : Closed P) (v : Proof Δ (Prefix.below (induction P) t z)) (b : Bool)
    (e : Proof Δ (.eq t (join (gate b) x y))) (r : Proof Δ (.eq (read Quotation.left t) .one))
    (s : Proof Δ (.eq (read Quotation.right t) .one)) :
    Proof Δ (.eq (.binary P t z) .one) := by
  let f := Term.numeral (n := n) (program (gate b))
  have a : Proof Δ (valid x) := (priorLeft step x (cons y .zero) (.numeral 2) f .zero).symmEq.eqTrans
    ((replace _ e.symmEq).eqTrans r)
  have k : Proof Δ (valid y) := (priorRight step x y .zero (.numeral 2) f .zero).symmEq.eqTrans
    ((replace _ e.symmEq).eqTrans s)
  have h := liveEq (mapTwo (Prefix.before _) e (.refl _)) v
  have l : Proof Δ (lower (join (gate b) x y) (.unary .succ x)) :=
    withinOf ((addComm _ _).eqTrans (MP.descend (nodeRightGap _ _)
      (MP.descend (nodeRightGap _ _) (MP.descend (nodeRightGap _ _) (nodeGap _ _)))).symmEq)
  have m : Proof Δ (lower (join (gate b) x y) (.unary .succ y)) :=
    withinOf ((addComm _ _).eqTrans (MP.descend (nodeRightGap _ _)
      (MP.descend (nodeRightGap _ _) (MP.descend (nodeRightGap _ _)
        (MP.descend (nodeRightGap _ _) (nodeGap _ _))))).symmEq)
  exact (mapTwo P e (.refl _)).eqTrans (C.both b ((take P (Prefix.get _ h l)).impElim a)
    ((take P (Prefix.get _ h m)).impElim k))

end Grammar
end Verify
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer