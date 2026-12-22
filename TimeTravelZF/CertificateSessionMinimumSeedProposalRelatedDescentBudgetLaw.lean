import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBudgetCases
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

open OpenCode (Part)
open TreeScan (memTransport presentHead presentTail)
open NumberLift (canonical pairCtx renameCtx)
variable {g : Term n}

namespace Budget
open Inaccessible.Induction Inaccessible.Induction.Provenance Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open BodyInduction (formStep entry difference appTag appPair)
open BodyInduction.Read (args payload allowance top read)
open Translation (split)
variable {m : Term n}

def nil (m d : Term n) : spec.Case m d .zero := by
  intro Γ _
  apply write
  have h : Proof (fits m d .zero :: Γ) (fits m d .zero) := .logical (.premise .zero)
  exact .impIntro (.absurd (h.conjLeft.impElim (Bounds.nullEq Bounds.formRows)))

def known (m d x y : Term n) (j : Nat) (lt : j < 4) :
    spec.Case m d (split (.numeral j) x y) := by
  intro Γ q
  apply write
  match j with
  | 0 => exact .impIntro ((atomic _ _ _).eqTrans (atomic _ _ _).symmEq)
  | 1 =>
    let A := fits m d (split (.numeral 1) x y)
    have h : Proof (A :: Γ) A := .logical (.premise .zero)
    have p := h.conjRight.conjLeft
    have r := h.conjRight.conjRight
    have l := rightBound (Δ := A :: Γ) .one (pair x y)
    have i := take (spec.usePrior (PRA.under A q) (WidthScan.less d l))
    have e := i.impElim (.conjIntro (liveEq (Bounds.negativeArity _) h.conjLeft)
      (.conjIntro (small p l) (small r l)))
    exact .impIntro ((neg p).eqTrans ((mapTwo .nodeCode (.refl _) e).eqTrans (neg r).symmEq))
  | 2 =>
    let A := fits m d (split (.numeral 2) x y)
    have h : Proof (A :: Γ) A := .logical (.premise .zero)
    have p := h.conjRight.conjLeft
    have r := h.conjRight.conjRight
    have l := Translation.lhsLt (Δ := A :: Γ) (.numeral 2) x y
    have u := Translation.rhsLt (Δ := A :: Γ) (.numeral 2) x y
    have i := take (spec.usePrior (PRA.under A q) (WidthScan.less d l))
    have t := take (spec.usePrior (PRA.under A q) (WidthScan.less d u))
    have ok := BodyInduction.bothLive (Bounds.andArity x y) h.conjLeft
    have e := i.impElim (.conjIntro ok.conjLeft (.conjIntro (small p l) (small r l)))
    have f := t.impElim (.conjIntro ok.conjRight (.conjIntro (small p u) (small r u)))
    exact .impIntro ((conj p).eqTrans ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode e f)).eqTrans
      (conj r).symmEq))
  | 3 =>
    let A := fits m d (split (.numeral 3) x y)
    have h : Proof (A :: Γ) A := .logical (.premise .zero)
    have p := h.conjRight.conjLeft
    have r := h.conjRight.conjRight
    have l := rightBound (Δ := A :: Γ) (.numeral 3) (pair x y)
    have i := take (spec.usePrior (PRA.under A q) (WidthScan.deeper d l))
    have e := i.impElim (.conjIntro (bodyLive (liveEq (Bounds.existentialArity _) h.conjLeft))
      (.conjIntro (deeper p l) (deeper r l)))
    exact .impIntro ((bind p).eqTrans ((mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _) e))).eqTrans (bind r).symmEq))
  | _+4 => omega

open Arithmetic.Certificate.Descent (bump bumpZero bumpNext)
def dispatch (j : Nat) (tag x : Term n)
    (yes : spec.Case m d (cons (.numeral j) x))
    (no : spec.Case m d (cons (Nat.repeat (Term.unary .succ) (j+1) (.unary .pred tag)) x)) :
    spec.Case m d (cons (Nat.repeat (Term.unary .succ) j tag) x) := by
  intro Γ h
  refine casesOf (zeroCases tag) ?_ ?_
  · have e : Proof (.eq tag .zero :: Γ) (.eq tag .zero) := .logical (.premise .zero)
    have v := bump j e
    rw [bumpZero] at v
    exact spec.changeCase (mapTwo .nodeCode v (.refl x)) (PRA.under _ h) yes
  · let E := Formula.eq tag (.unary .succ (.unary .pred tag))
    have e : Proof (E :: Γ) E := .logical (.premise .zero)
    have v := bump j e
    rw [bumpNext] at v
    exact spec.changeCase (mapTwo .nodeCode v (.refl x)) (PRA.under _ h) no

def nodes (m d t x y : Term n) : spec.Case m d (split t x y) := by
  refine dispatch 0 t _ (known _ _ _ _ 0 (by decide)) ?_
  refine dispatch 1 _ _ (known _ _ _ _ 1 (by decide)) ?_
  refine dispatch 2 _ _ (known _ _ _ _ 2 (by decide)) ?_
  refine dispatch 3 _ _ (known _ _ _ _ 3 (by decide)) ?_
  intro Γ _
  apply write
  exact .impIntro (.absurd (.impElim (.conjLeft (.logical (.premise .zero)))
    (Bounds.overflow Bounds.formRows _ _)))

def replace (e : Proof Δ (.eq a b)) (h : Proof Δ (room b d x)) : Proof Δ (room a d x) :=
  .conjIntro (replaceBound e.symmEq (.refl _) h.conjLeft)
    (replaceBound (mapTwo .sub e.symmEq (.refl _)) (.refl _) h.conjRight)

def shift (e : Proof Δ (.eq a b)) : Proof Δ (.eq (run a d x) (run b d x)) :=
  mapTwo (paramCourse formStep) (mapTwo .pairCode (.refl _) (mapTwo .sub e (.refl _))) e

def compare (ok : Proof Δ (nonzeroTerm (.unary formulaArity x)))
    (l : Proof Δ (room a d x)) (r : Proof Δ (room b d x)) :
    Proof Δ (.eq (run a d x) (run b d x)) := by
  have e := pairFields.left (Γ := Δ) a b
  have f := pairFields.right (Γ := Δ) a b
  have g := take (spec.prove (Δ := Δ) (spec.assemble nil nodes) (pair a b) d x)
  exact (shift e.symmEq).eqTrans ((g.impElim (.conjIntro ok
    (.conjIntro (replace e l) (replace f r)))).eqTrans (shift f))
end Budget
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer