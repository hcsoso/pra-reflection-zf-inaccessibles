import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenNormal
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainBatch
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

namespace NumberLift
open Inaccessible.Induction Inaccessible.Induction.Provenance Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open Script.Scan (nonzeroTerm liveEq)
open Transfer Aux Aux.Replay
open Translation (lhsLt rhsLt)
open Indexed (W fetch)
open Substitution (lift)
open Opening (R C Rmap Cmap)
open Target (l r)
open RenameCode (shift)
variable {x y a b d m i j w z k u v : Term n} {p q s : Program 2} {f g : Program 3}

set_option maxHeartbeats 140000

open Elevate (num joinMap tagMap Miss)
open SourceProgram.Checked (taggedAt pairedAt)
open LiftNumber (numStep numP stepFor)
open Translation (split)

attribute [local irreducible] Arithmetic.Certificate.program

def parts {j : Nat} (h : Proof Δ (.eq (joinCode j a b) (joinCode j x y))) :
    Proof Δ (.conj (.eq a x) (.eq b y)) := by
  have k := (Script.Scan.tailEq (Δ := Δ) (.numeral j) (pair a b)).symmEq.eqTrans
    ((mapOne .rightCode (mapOne .pred h)).eqTrans (Script.Scan.tailEq _ _))
  exact .conjIntro ((pairFields.left _ _).symmEq.eqTrans ((mapOne .leftCode k).eqTrans (pairFields.left _ _)))
    ((pairFields.right _ _).symmEq.eqTrans ((mapOne .rightCode k).eqTrans (pairFields.right _ _)))
def body {j : Nat} (h : Proof Δ (.eq (tagTerm j a) (tagTerm j x))) : Proof Δ (.eq a x) :=
  (Script.Scan.tailEq _ _).symmEq.eqTrans ((mapOne .rightCode (mapOne .pred h)).eqTrans (Script.Scan.tailEq _ _))
def head (h : Proof Δ (.eq (cons i a) (cons j b))) : Proof Δ (.eq i j) :=
  (Script.Scan.headEq _ _).symmEq.eqTrans ((mapOne .leftCode (mapOne .pred h)).eqTrans (Script.Scan.headEq _ _))

def law (b : Bool) (d x : Term n) := if b then Formula.imp (term x) (term (.binary numP x d))
  else Formula.imp (fixed x) (fixed (.binary (Indexed.scan (stepFor numP)) x d))
def spec (b : Bool) : Spec := ⟨Test.code (law b (.var 1) (.var 2) (n := 3))⟩
theorem plain (b : Bool) : QuantifierFree (law b (.var (n := 3) 1) (.var 2)) := by
  cases b <;> exact .imp (.eq _ _) (.eq _ _)
theorem lawSub (b : Bool) (m d x : Term n) :
    (law b (.var 1) (.var 2)).subst (Scan.inputs m d x) = law b d x := by
  cases b <;> simp only [law,term,fixed,num,Consistency.num,R,Evaluation.raw,AddressCode.quoted,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst,↓reduceIte,Bool.false_eq_true]
  all_goals rfl
variable {mode : Bool}
def write (h : Proof Δ (law mode d x)) : Proof Δ ((spec mode).claim m d x) := by
  rw [← lawSub mode m] at h
  exact (Test.correct (Scan.inputs m d x) (plain mode)).give h
def read (h : Proof Δ ((spec mode).claim m d x)) : Proof Δ (law mode d x) := by
  rw [← lawSub mode m]
  exact (Test.correct (Scan.inputs m d x) (plain mode)).take h

structure Rules (mode : Bool) (count : Nat) where
  empty : ∀ {n : Nat} (m d : Term n), (spec mode).Case m d .zero
  known : ∀ {n : Nat} (m d x y : Term n) (j : Nat), j < count →
    (spec mode).Case m d (joinCode j x y)
  other : ∀ {n : Nat} {Δ : List (Formula n)} {j : Term n} (d x y : Term n),
    Miss Δ j count → Proof Δ (law mode d (split j x y))
variable {count : Nat}
def search (c : Rules mode count) (m d j x y : Term n) (k : Nat) (bound : k ≤ count) :
    ∀ (Γ : List (Formula n)), Miss Γ j k →
      Proof Γ ((spec mode).prior (WidthScan.key (split j x y) d) m) →
      Proof Γ ((spec mode).claim m d (split j x y)) := by
  by_cases lt : k < count
  · have ih := @search c m d j x y (k+1) lt
    intro Γ no h
    let E := Formula.eq j (.numeral k)
    refine casesOf (P := E) (Q := E.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
    · exact (spec mode).changeCase (mapTwo .nodeCode (assumeEq : Proof (E :: Γ) E) (.refl _))
        (PRA.under _ h) (c.known m d x y k lt)
    · refine ih _ ?_ (PRA.under _ h)
      intro i hi
      by_cases e : i = k
      · subst i
        exact .logical (.premise .zero)
      exact PRA.under _ (no i (by omega))
  · have e : k = count := by omega
    subst k
    intro Γ no _
    exact write (c.other d x y no)
termination_by count - k

def localRule (c : Rules mode count) : (spec mode).Local :=
  (spec mode).assemble c.empty
    (fun m d j x y Γ => search c m d j x y 0 (by omega) Γ (fun _ lt => False.elim (by omega)))
def global (c : Rules mode count) (d x : Term n) : Proof Δ (law mode d x) :=
  read ((spec mode).prove (localRule c) .zero d x)
end NumberLift
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer