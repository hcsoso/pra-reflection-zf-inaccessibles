import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentSwapSteps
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

open Lowering
open Opening (C R good)
open TreeScan (clashCell cutCell unaryCell terminal deniedCtx)
open TreeSyntax (ok)
open Evaluation (raw)
variable {S : Opening.Supports .number P NumberLift.check}

namespace Swap
open Inaccessible.Induction Inaccessible.Induction.Provenance Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open Aux Aux.Replay
open Translation (split)
open Opening (R C Rmap Cmap)
open Elevate (Miss run joinMap tagMap)
open NumberLift (fixed body parts head rewrite canonical renameCtx pairCtx unpairCtx)
variable {m g : Term n}

variable {o : Term n}

def known (m d o x y : Term n) (j : Nat) (lt : j < 12) : Case m d o (joinCode j x y) := by
  match j with
  | 0 => intro Γ _; exact write (step0 d o x y)
  | 1 => intro Γ _; exact write (step1 d o x y)
  | 2 => intro Γ _; exact write (step2 d o x y)
  | 3 => intro Γ _; exact write (step3 d o (pair x y))
  | 4 => intro Γ _; exact write (step4 d o (pair x y))
  | 5 => intro Γ _; exact write (step5 d o x y)
  | 6 => intro Γ _; exact write (step6 d o x y)
  | 7 => intro Γ _; exact write (step7 d o x y)
  | 8 => intro Γ h; exact step8 m d o (pair x y) h
  | 9 => intro Γ h; exact step9 m d o x y h
  | 10 => intro Γ h; exact step10 m d o (pair x y) h
  | 11 => intro Γ h; exact step11 m d o (pair x y) h
  | j+12 => omega
def other {j : Term n} (d o x y : Term n) (h : Miss Δ j 12) : Proof Δ (law d o (split j x y)) := by
  have e := Elevate.unknownRead (j := _) (Δ := _) (fun i lt => h i (by omega)) (pair x y)
  exact .impIntro (.absurd (.impElim (PRA.under _ (h 11 (by decide)))
    (head ((Proof.logical (.premise .zero)).symmEq.eqTrans (PRA.under _ e)))))

def search (m d o j x y : Term n) (k : Nat) (bound : k ≤ 12) :
    ∀ (Γ : List (Formula n)), Miss Γ j k →
      Proof Γ (outer.prior (key (split j x y) d o) m) →
      Proof Γ (inner.claim d o (split j x y)) := by
  by_cases lt : k < 12
  · have ih := @search m d o j x y (k+1) lt
    intro Γ no h
    let E := Formula.eq j (.numeral k)
    refine casesOf (P := E) (Q := E.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
    · exact change (mapTwo .nodeCode (assumeEq : Proof (E :: Γ) E) (.refl _))
        (PRA.under _ h) (known m d o x y k lt)
    · refine ih _ ?_ (PRA.under _ h)
      intro i hi
      by_cases e : i = k
      · subst i
        exact .logical (.premise .zero)
      exact PRA.under _ (no i (by omega))
  · have e : k = 12 := by omega
    subst k
    intro Γ no _
    exact write (other d o x y no)
termination_by 12 - k


def localStep (m d o x : Term n) : Case m d o x := by
  intro Γ h
  refine casesOf (zeroCases x) ?_ ?_
  · refine change (assumeEq : Proof (.eq x .zero :: Γ) _) (PRA.under _ h) ?_
    intro Ξ _
    exact write (.impIntro (.absurd (.impElim (.succNotZero _)
      ((Internal.nodeEq _ _).symmEq.eqTrans (Elevate.readZero.symmEq.eqTrans assumeEq)))))
  · let E := Formula.eq x (.unary .succ (.unary .pred x))
    have e : Proof (E :: Γ) E := .logical (.premise .zero)
    have nz : Proof (E :: Γ) (nonzeroTerm x) := liveEq e.symmEq (.succNotZero _)
    have q := (PairRange.nonempty nz).symmEq.eqTrans
      (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq)
    exact change q (PRA.under E h) (fun {Ξ} => search m d o _ _ _ 0 (by decide) Ξ (fun _ lt => False.elim (by omega)))

def objStart (x : Term n) : Proof Δ (.eq (.unary LiftNumber.obj x) (Elevate.run x .zero)) :=
  ternaryComp RenameCode.rename _ _ _ (Fin.cases x Fin.elim0)
    (.equation (.proj 0 _)) (.equation (.zero _)) (constantAt 1 _)
def commute (h : Proof Δ (fixed x)) :
    Proof Δ (.eq (.unary LiftNumber.obj (.unary LiftNumber.number x))
      (.unary LiftNumber.number (.unary LiftNumber.obj x))) :=
  (objStart _).eqTrans ((oMap .zero (Inert.start x)).eqTrans
    (((get (outer.prove (inductionRule localStep) .zero .zero (WidthScan.key x .zero))).impElim h).eqTrans
      ((Inert.start _).eqTrans (nMap .zero (objStart x))).symmEq))
end Swap
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer