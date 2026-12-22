import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenUnknown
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

namespace Elevate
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
attribute [local irreducible] Arithmetic.Certificate.program
set_option maxHeartbeats 140000

open Rename (act)
open Rename.Target (entry)

def known (m d x y : Term n) (j : Nat) (lt : j < 11) :
    spec.Case m d (joinCode j x y) := by
  intro Γ h
  apply write
  match j with
  | 0 => exact atom0 _ _ _ _
  | 1 => exact atom1 _ _ _ _
  | 2 => exact atom2 _ _ _ _
  | 3 => exact atom3 _ _ _
  | 4 => exact atom4 _ _ _
  | 5 => exact atom5 _ _ _ _
  | 6 => exact atom6 _ _ _ _
  | 7 => exact atom7 _ _ _ _
  | 8 => exact atom8 (read (spec.usePrior h (WidthScan.less d (rightBound (.numeral 8) (pair x y)))))
  | 9 =>
    exact atom9 (read (spec.usePrior h (WidthScan.less d (lhsLt (.numeral 9) x y))))
      (read (spec.usePrior h (WidthScan.less d (rhsLt (.numeral 9) x y))))
  | 10 => exact atom10 (read (spec.usePrior h (WidthScan.deeper d (rightBound (.numeral 10) (pair x y)))))
  | j+11 => exact False.elim (by omega)
def search (m d j x y : Term n) (k : Nat) (bound : k ≤ 11) :
    ∀ (Γ : List (Formula n)), Miss Γ j k →
      Proof Γ (spec.prior (key (Translation.split j x y) d) m) →
      Proof Γ (spec.claim m d (Translation.split j x y)) := by
  by_cases lt : k < 11
  · have ih := @search m d j x y (k+1) lt
    intro Γ no h
    let E := Formula.eq j (.numeral k)
    refine casesOf (P := E) (Q := E.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
    · exact spec.changeCase (mapTwo .nodeCode (assumeEq : Proof (E :: Γ) E) (.refl _))
        (PRA.under _ h) (known m d x y k lt)
    · refine ih _ ?_ (PRA.under _ h)
      intro i hi
      by_cases e : i = k
      · subst i
        exact .logical (.premise .zero)
      exact PRA.under _ (no i (by omega))

  · have e : k = 11 := by omega
    subst k
    intro Γ no h
    exact write (large no (read (spec.usePrior h (WidthScan.less d (rightBound j (pair x y))))))
termination_by 11 - k

def localRule : spec.Local :=
  spec.assemble (fun m d _ _ => write (atomZero m d))
    (fun m d j x y Γ => search m d j x y 0 (by decide) Γ (fun _ lt => False.elim (by omega)))

def closed (x : Term n) :
    Proof Δ (.eq (R (.unary LiftNumber.obj x)) (.unary Commute.targetLift (R x))) := by
  let σ : Fin 1 → Term n := Fin.cases x Fin.elim0
  let ρ : Fin 1 → Term n := Fin.cases (R x) Fin.elim0
  have a : Proof Δ (.eq (.unary LiftNumber.obj x) (run x .zero)) :=
    ternaryComp RenameCode.rename _ _ _ σ (.equation (.proj 0 σ)) (.equation (.zero σ)) (constantAt 1 σ)
  have b := (binaryComp (Commute.targetRename liftIndex) _ _ ρ
    (Proof.equation (Δ := Δ) (.proj 0 ρ)) (.equation (.zero ρ))).eqTrans
    (Commute.launch liftIndex (R x) .zero)
  have eq := subZero (Δ := Δ) (R x)
  have h := read (spec.prove (Δ := Δ) localRule (R x) .zero x)
  have k := (h.impElim (withinOf (addComm .zero (R x) |>.eqTrans (addZero _)))).impElim
    (replaceBound eq.symmEq (.refl _) (withinSelf _))
  exact (Rmap a).eqTrans (k.eqTrans ((mapTwo (paramCourse (Rename.Target.step liftIndex))
    (mapTwo .pairCode (.refl _) eq) (.refl _)).eqTrans b.symmEq))
end Elevate
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer