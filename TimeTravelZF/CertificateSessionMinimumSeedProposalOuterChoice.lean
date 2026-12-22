import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedRead
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterStructuralDeny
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

def holds (P : Program 2) (z x : Term n) := Formula.eq (.binary P z x) .one
def law (P Q : Program 2) (z x : Term n) := Formula.imp (holds P z x).neg (holds Q z x)
def join (P Q : Program 2) := Test.code (law P Q (.var (n := 2) 0) (.var 1))

theorem sub (P Q : Program 2) (z x : Term n) :
    (law P Q (.var (n := 2) 0) (.var 1)).subst (slots z x) = law P Q z x := by
  simp only [law,holds,Formula.neg,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst]
  rfl

def give (h : Proof Δ (law R S s l)) : Proof Δ (holds (join R S) s l) := by
  rw [← sub] at h
  exact (Test.correct _ (.imp (.imp (.eq _ _) .falsum) (.eq _ _))).give h

def take (h : Proof Δ (holds (join R S) s l)) : Proof Δ (law R S s l) := by
  rw [← sub]
  exact (Test.correct _ (.imp (.imp (.eq _ _) .falsum) (.eq _ _))).take h

def left (Q : Program 2) (h : Proof Δ (holds R s l)) : Proof Δ (holds (join R Q) s l) :=
  give (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ h))))

def right (P : Program 2) (h : Proof Δ (holds S s l)) : Proof Δ (holds (join P S) s l) :=
  give (.impIntro (PRA.under _ h))

def select {f a b : Term n}
    (p : HistoryRow L (Formula.eq f .one :: Δ) a b j)
    (q : HistoryRow L ((Formula.eq f .one).neg :: Δ) a b j) : HistoryRow L Δ a b j := by
  refine ⟨RootCode.guardTerm f p.code q.code, TreeScan.Orient.split (.eq f .one) ?_ ?_⟩
  · exact (mapOne (course (Scan.step (rules L).scanner))
      (RootCode.yes p.code q.code (.logical (.premise .zero)))).eqTrans p.check
  · exact (mapOne (course (Scan.step (rules L).scanner))
      (RootCode.no p.code q.code (.logical (.premise .zero)))).eqTrans q.check

open Structural (condition Kind)
def test (k : Kind) := Test.code (Structural.condition k (.var (n := 2) 1))
theorem subTest (k : Kind) (z x : Term n) :
    (Structural.condition k (.var (n := 2) 1)).subst (slots z x) = Structural.condition k x := by
  cases k <;> simp only [Structural.condition,Structural.tip,Structural.needed,Kind.accepts,
    Kind.needL,Kind.needR,Kind.flag,Script.Scan.nonzeroTerm,TreeScan.lhs,TreeScan.rhs,
    Script.Scan.tl,Formula.neg,Formula.subst,Term.subst_ternary,Term.subst_unary,
    Term.subst_one,Term.subst_zero,Term.subst,ite_true,ite_false,Bool.false_eq_true] <;> rfl

def introTest (k : Kind) (z : Term n) (h : Proof Δ (Structural.condition k l)) :
    Proof Δ (holds (test k) z l) := by
  rw [← subTest k z] at h
  exact (Test.correct _ (Structural.qf k _)).give h

def elimTest (k : Kind) (h : Proof Δ (holds (test k) s l)) : Proof Δ (Structural.condition k l) := by
  rw [← subTest k s]
  exact (Test.correct _ (Structural.qf k _)).take h

end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
