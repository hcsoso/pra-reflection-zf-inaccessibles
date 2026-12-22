import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBody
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

open Script.Scan (needLive passLive)
open ArityProgram (formulaArity)
open Descend (arg nextNeg nextConj nextEx)
open Sequence (headEq restEq)

namespace Object
open Inaccessible.Induction Inaccessible.Induction.Provenance Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open Aux Aux.Replay
open Translation (split)
open Opening (R C Rmap Cmap)
open Elevate (Miss run)
open NumberLift (fixed body parts head rewrite canonical renameCtx pairCtx unpairCtx)
variable {m g : Term n}
def law (d x : Term n) := Formula.imp (fixed x) (NumberLift.fixed (Elevate.run x d))
def spec : Spec := ⟨Test.code (law (.var 1) (.var 2) (n := 3))⟩
theorem plain : QuantifierFree (law (.var (n := 3) 1) (.var 2)) := .imp (.eq _ _) (.eq _ _)
theorem lawSub (m d x : Term n) :
    (law (.var 1) (.var 2)).subst (Scan.inputs m d x) = law d x := by
  simp only [law,NumberLift.fixed,R,Evaluation.raw,AddressCode.quoted,Elevate.run,
    Formula.subst,Term.subst_ternary,Term.subst_unary,Term.subst_binary,Term.subst_one,Term.subst_zero,Term.subst]
  rfl
def write (h : Proof Δ (law d x)) : Proof Δ (spec.claim m d x) := by
  rw [← lawSub m] at h
  exact (Test.correct (Scan.inputs m d x) plain).give h
def read (h : Proof Δ (spec.claim m d x)) : Proof Δ (law d x) := by
  rw [← lawSub m]
  exact (Test.correct (Scan.inputs m d x) plain).take h

structure Rules (count : Nat) where
  empty : ∀ {n : Nat} (m d : Term n), spec.Case m d .zero
  known : ∀ {n : Nat} (m d x y : Term n) (j : Nat), j < count →
    spec.Case m d (joinCode j x y)
  other : ∀ {n : Nat} {Δ : List (Formula n)} {j : Term n} (d x y : Term n),
    Miss Δ j count → Proof Δ (law d (split j x y))
variable {count : Nat}
def search (c : Rules count) (m d j x y : Term n) (k : Nat) (bound : k ≤ count) :
    ∀ (Γ : List (Formula n)), Miss Γ j k →
      Proof Γ (spec.prior (WidthScan.key (split j x y) d) m) →
      Proof Γ (spec.claim m d (split j x y)) := by
  by_cases lt : k < count
  · have ih := @search c m d j x y (k+1) lt
    intro Γ no h
    let E := Formula.eq j (.numeral k)
    refine casesOf (P := E) (Q := E.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
    · exact spec.changeCase (mapTwo .nodeCode (assumeEq : Proof (E :: Γ) E) (.refl _))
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

def localRule (c : Rules count) : spec.Local :=
  spec.assemble c.empty
    (fun m d j x y Γ => search c m d j x y 0 (by omega) Γ (fun _ lt => False.elim (by omega)))
def global (c : Rules count) (d x : Term n) : Proof Δ (law d x) :=
  read (spec.prove (localRule c) .zero d x)

end Object
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer