import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedFormulaTermSteps
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainBatch
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.NumberFormula
open Script.Scan Inputs Inputs.Archive Inputs.Archive.Links
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open Assembly
variable {g x y t a b d i j m : Term n}
set_option maxRecDepth 6500
set_option maxHeartbeats 230000


open Grid Birth Anchor ObjectWalk
open Library Library.Partial Lowering
open LiftNumber (numP)
open NumberLift (term)
variable {k u v w r : Term n}

namespace Terms
def empty (m i : Term n) : spec.Case m i .zero := by
  intro Γ _
  apply Terms.write
  let H := pre (fst m) (fst (snd m)) (snd (snd m)) .zero
  have r : Proof (H :: Γ) H := .logical (.premise .zero)
  exact .impIntro (.absurd (.impElim (.succNotZero _)
    ((Internal.nodeEq _ _).symmEq.eqTrans (NumberLift.readEmpty.symmEq.eqTrans r.conjRight))))
def other (m i x y : Term n) (no : Elevate.Miss Δ j 5) :
    Proof Δ (spec.claim m i (Translation.split j x y)) := by
  apply Terms.write
  let H := pre (fst m) (fst (snd m)) (snd (snd m)) (Translation.split j x y)
  have r : Proof (H :: Δ) H := .logical (.premise .zero)
  exact .impIntro (.absurd (.impElim (PRA.under _ (no 4 (by decide)))
    (NumberLift.head (r.conjRight.symmEq.eqTrans (PRA.under _ (NumberLift.readOther no x y))))))
def known (m d x y : Term n) (j : Nat) (lt : j < 5) :
    spec.Case m d (joinCode j x y) := by
  intro Γ h
  apply Terms.write
  match j with
  | 0 => exact variableAt _
  | 1 => exact constant _
  | 2 => exact successor (Terms.read (spec.usePrior h (WidthScan.less d (rightBound (.numeral 2) (pair x y)))))
  | 3 =>
    exact bin3 (Terms.read (spec.usePrior h (WidthScan.less d (Translation.lhsLt (.numeral 3) x y))))
      (Terms.read (spec.usePrior h (WidthScan.less d (Translation.rhsLt (.numeral 3) x y))))
  | 4 =>
    exact bin4 (Terms.read (spec.usePrior h (WidthScan.less d (Translation.lhsLt (.numeral 4) x y))))
      (Terms.read (spec.usePrior h (WidthScan.less d (Translation.rhsLt (.numeral 4) x y))))
  | j+5 => exact False.elim (by omega)
def search (m d j x y : Term n) (k : Nat) (bound : k ≤ 5) :
    ∀ (Γ : List (Formula n)), Elevate.Miss Γ j k →
      Proof Γ (spec.prior (WidthScan.key (Translation.split j x y) d) m) →
      Proof Γ (spec.claim m d (Translation.split j x y)) := by
  by_cases lt : k < 5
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

  · have e : k = 5 := by omega
    subst k
    intro Γ no _
    exact Terms.other m d x y no
termination_by 5 - k


def localRule : spec.Local :=
  spec.assemble empty
    (fun m d j x y Γ => search m d j x y 0 (by decide) Γ (fun _ lt => False.elim (by omega)))
end Terms

def close (rd : Proof Δ (SlotMap.reads liftIndex g k .zero x y))
    (le : Proof Δ (Internal.lower g t)) (reg : Proof Δ (NumberLift.term t)) (i : Term n) :
    Proof Δ (.eq (Fusion.closeAt i x t) (Fusion.closeAt i y (.binary numP t (plus i k)))) := by
  let m := pair k (pair x y)
  have a := pairFields.left (Γ := Δ) k (pair x y)
  have b := pairFields.right (Γ := Δ) k (pair x y)
  have l := (mapOne .leftCode b).eqTrans (pairFields.left x y)
  have r := (mapOne .rightCode b).eqTrans (pairFields.right x y)
  have h := Terms.read (Terms.spec.prove (Δ := Δ) Terms.localRule m i t)
  have s : Proof Δ (SlotMap.reads liftIndex t (fst m) .zero (fst (snd m)) (snd (snd m))) :=
    (mapTwo (Inputs.check (SlotMap.test liftIndex)) (.refl _) (mapTwo .pairCode
      (mapTwo .pairCode a (.refl _)) (mapTwo .pairCode l r))).eqTrans (restrictSlots rd le)
  have eq := h.impElim (.conjIntro s reg)
  exact (mapTwo Library.Partial.closeCode (.refl _) (mapTwo .pairCode (.refl _) l.symmEq)).eqTrans
    (eq.eqTrans (mapTwo Library.Partial.closeCode (mapTwo numP (.refl _) (mapTwo .add (.refl _) a))
      (mapTwo .pairCode (.refl _) r)))

end TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.NumberFormula
end TimeTravelZF.Aux.Replay.Numeric.Internal