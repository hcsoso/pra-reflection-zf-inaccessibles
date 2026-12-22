import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedRulePlan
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

structure Driver where
  f : Traversal.Rules
  rank : Program 1
  legal : Program 2
  result : Program 3

namespace Driver
variable (D : Driver)


def active (z s : Term n) := Formula.eq (.binary D.legal z s) .one
def valid (z s v : Term n) := Formula.eq (.ternary D.result z s v) .one
def degree (s : Term n) := Term.unary D.f.degree s
def left (s : Term n) := Term.unary D.f.left s
def right (s : Term n) := Term.unary D.f.right s
def pay (s : Term n) := Term.unary Traversal.count (.unary D.rank s)
def child (s a : Term n) := choose a (D.left s) (D.right s)
def fee (s a : Term n) :=
  choose a (choose (.unary .pred (D.degree s)) .one
    (.unary .succ (.unary .succ (D.pay (D.right s))))) .one

def state (mark want cost : Term n) := pair mark (pair want cost)
def want (r : Term n) := fst (snd r)
def owed (r : Term n) := snd (snd r)
def legalFrame (z h r : Term n) :=
  let s := TupleCode.first h
  let a := rest h
  Formula.conj (.eq (fst r) .one)
    (.conj (.eq s (want r))
      (.conj (D.active z s)
        (.conj (nonzeroTerm (D.degree s))
          (.imp (nonzeroTerm a) (.conj (nonzeroTerm (.unary .pred (D.degree s)))
            (D.valid z (D.left s) (.unary .pred a)))))))
def mark : Program 3 := Test.code (D.legalFrame (.var 0) (.var 1) (.var 2))
def base : Program 1 := Test.term (state .one (snd (.var 0)) .zero)
def addFrame (h r p : Term n) :=
  state (.ternary D.mark (fst p) h r) (D.child (TupleCode.first h) (rest h))
    (.binary .add (D.fee (TupleCode.first h) (rest h)) (owed r))
def step : Program 3 := Test.term (D.addFrame (.var 0) (.var 1) (.var 2))
def stack (p k : Term n) := Term.binary (Lists.fold base D.step) k p
def sound (p k : Term n) := Formula.eq (fst (D.stack p k)) .one

theorem frameSub (z h r : Term n) :
    (D.legalFrame (.var 0) (.var 1) (.var 2)).subst (Scan.inputs z h r) =
      D.legalFrame z h r := by
  simp only [legalFrame,TupleCode.first,rest,active,degree,left,valid,nonzeroTerm,Formula.neg,
    fst,snd,want,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_ternary,
    Term.subst_one,Term.subst_zero,Term.subst]
  rfl

def markIn (h : Proof Δ (D.legalFrame z x r)) :
    Proof Δ (.eq (.ternary D.mark z x r) .one) := by
  rw [← frameSub] at h
  exact (Test.correct _ (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _)
    (.conj (.imp (.eq _ _) .falsum) (.imp (.imp (.eq _ _) .falsum)
      (.conj (.imp (.eq _ _) .falsum) (.eq _ _)))))))).give h

def markOut (h : Proof Δ (.eq (.ternary D.mark z x r) .one)) :
    Proof Δ (D.legalFrame z x r) := by
  rw [← frameSub]
  exact (Test.correct _ (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _)
    (.conj (.imp (.eq _ _) .falsum) (.imp (.imp (.eq _ _) .falsum)
      (.conj (.imp (.eq _ _) .falsum) (.eq _ _)))))))).take h

def empty (p : Term n) : Proof Δ (.eq (D.stack p .zero) (state .one (snd p) .zero)) := by
  refine (foldNil _ _ _).eqTrans ?_
  have e := termEq (Δ := Δ) (Fin.cases p Fin.elim0) (state .one (snd (.var 0)) .zero)
  simp only [state,Travel.pair,snd,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst] at e
  exact e

def pushed (p h k : Term n) : Proof Δ (.eq (D.stack p (cons h k))
    (D.addFrame h (D.stack p k) p)) := by
  refine (foldCons _ _ _ _ _).eqTrans ?_
  have e := termEq (Δ := Δ) (Scan.inputs h (D.stack p k) p) (D.addFrame (.var 0) (.var 1) (.var 2))
  simp only [addFrame,state,Travel.pair,snd,fst,owed,child,fee,degree,left,right,pay,Traversal.choose,
    TupleCode.first,rest,Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_one,Term.subst] at e
  exact e

end Driver
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer