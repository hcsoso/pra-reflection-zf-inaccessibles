import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterEnumerate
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

namespace Route
variable (P : Program 2) {z s a g l r : Term n} {j : Nat}

def closed (z t : Term n) := all P (paths t) (pair z t)
def test := Test.code (closed P (.var (n := 2) 0) (.var 1))
def holds (z t : Term n) := Formula.eq (.binary (test P) z t) .one
theorem spec (z t : Term n) :
    (closed P (.var 0) (.var 1)).subst (slots z t) = closed P z t := by
  simp only [closed,all,paths,pair,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
  rfl
def pack (v : Proof Δ (closed P z t)) : Proof Δ (holds P z t) := by
  rw [← spec] at v
  exact (Test.correct _ (.eq _ _)).give v
def unpack (v : Proof Δ (holds P z t)) : Proof Δ (closed P z t) := by
  rw [← spec]
  exact (Test.correct _ (.eq _ _)).take v

def leftAt (j : Nat) (s a g l r : Term n) :
    Proof Δ (.eq (child (bit false) (cell j s a g l r)) l) := by
  let h := pair s (pair (cons (.numeral j) a) g)
  have e := (mapOne .leftCode ((mapOne .rightCode ((mapOne .pred (nodeEq (Δ := Δ) h (pair l r))).eqTrans (predSucc _))).eqTrans (pairFields.right _ _))).eqTrans (pairFields.left _ _)
  exact (zeroBranch _ _).eqTrans e

def rightAt (j : Nat) (s a g l r : Term n) :
    Proof Δ (.eq (child (bit true) (cell j s a g l r)) r) := by
  let h := pair s (pair (cons (.numeral j) a) g)
  have e := (mapOne .rightCode ((mapOne .rightCode ((mapOne .pred (nodeEq (Δ := Δ) h (pair l r))).eqTrans (predSucc _))).eqTrans (pairFields.right _ _))).eqTrans (pairFields.right _ _)
  exact (succBranch _ _ _).eqTrans e

def combine (hereAt : Proof Δ (.eq (.binary P z (cell j s a g l r)) .one))
    (head : Proof Δ (all P (kids j l r) (pair z (cell j s a g l r)))) :
    Proof Δ (holds P z (cell j s a g l r)) :=
  pack P (transport P (scanEq j s a g l r) (.refl _) (insert P (here P hereAt) head))

def binary (h : Proof Δ (.eq (.binary P z (cell 2 s a g l r)) .one))
    (hl : Proof Δ (holds P z l)) (hr : Proof Δ (holds P z r)) :
    Proof Δ (holds P z (cell 2 s a g l r)) :=
  combine P h (merge P (grow P false (leftAt _ _ _ _ _ _) (unpack P hl))
    (grow P true (rightAt _ _ _ _ _ _) (unpack P hr)))

def unary (k : j = 1 ∨ j = 3 ∨ j = 6 ∨ j = 8)
    (h : Proof Δ (.eq (.binary P z (cell j s a g l r)) .one))
    (hl : Proof Δ (holds P z l)) : Proof Δ (holds P z (cell j s a g l r)) := by
  apply combine P h
  have eq : kids j l r = add false (paths l) := by rcases k with rfl | rfl | rfl | rfl <;> rfl
  rw [eq]
  exact grow P false (leftAt _ _ _ _ _ _) (unpack P hl)

def leaf (k : j ≠ 2 ∧ j ≠ 1 ∧ j ≠ 3 ∧ j ≠ 6 ∧ j ≠ 8)
    (h : Proof Δ (.eq (.binary P z (cell j s a g l r)) .one)) :
    Proof Δ (holds P z (cell j s a g l r)) := by
  apply combine P h
  obtain ⟨a,b,c,d,e⟩ := k
  simp only [kids,a,b,c,d,e,ite_false]
  exact allNil P _

def access (h : Proof Δ (holds P z t)) (lt : Proof Δ (lower (size (paths t)) (.unary .succ i))) :
    Proof Δ (.eq (.binary P z (follow (item i (paths t)) t)) .one) :=
  atIndex P (unpack P h) lt

end Route
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer