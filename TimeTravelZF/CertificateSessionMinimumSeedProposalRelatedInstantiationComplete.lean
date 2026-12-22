import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationSteps

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.Instantiation
open Inputs Inputs.Archive Inputs.Archive.Links ObjectWalk
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Assembly
open Cert (header pointer)
open Cert.Vault.Correspondence (agreement)
set_option maxRecDepth 6500
set_option maxHeartbeats 650000


open Inaccessible.Induction Aux Aux.Replay
open Indexed (W fetch)
open Substitution (lift)
open Target (raw l r)
open RenameCode (branch wrap)
variable {P : Program 3}

namespace Numerals
open Ternary

open Library Library.Partial Lowering
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
namespace Terms
def empty (m i : Term n) : spec.Case m i .zero := by
  intro Γ _
  apply Terms.write
  let H := pre (fst m) (fst (snd m)) (fst (snd (snd m))) (snd (snd (snd m))) .zero
  have r : Proof (H :: Γ) H := .logical (.premise .zero)
  exact .impIntro (.absurd (.impElim (.succNotZero _)
    ((Internal.nodeEq _ _).symmEq.eqTrans (NumberLift.readEmpty.symmEq.eqTrans r.conjRight))))
def other (m i x y : Term n) (no : Elevate.Miss Δ j 5) :
    Proof Δ (spec.claim m i (Translation.split j x y)) := by
  apply Terms.write
  let H := pre (fst m) (fst (snd m)) (fst (snd (snd m))) (snd (snd (snd m))) (Translation.split j x y)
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

def close : Close Numerals.op := by
  intro n Δ g k w x y t rd le reg i
  let m := pair k (pair x (pair y w))
  have a := pairFields.left (Γ := Δ) k (pair x (pair y w))
  have b := pairFields.right (Γ := Δ) k (pair x (pair y w))
  have l := (mapOne .leftCode b).eqTrans (pairFields.left _ _)
  have r := (mapOne .rightCode b).eqTrans (pairFields.right _ _)
  have u := (mapOne .leftCode r).eqTrans (pairFields.left _ _)
  have v := (mapOne .rightCode r).eqTrans (pairFields.right _ _)
  have h := Terms.read (Terms.spec.prove (Δ := Δ) Terms.localRule m i t)
  have s := ShiftLink.change (ShiftLink.narrow rd le) a v l u
  have eq := h.impElim (.conjIntro s reg)
  exact (mapTwo Partial.closeCode (.refl _) (mapTwo .pairCode (.refl _) u.symmEq)).eqTrans
    (eq.eqTrans (mapTwo Partial.closeCode (mapThree Numerals.op (.refl _) (mapTwo .add (.refl _) a) v)
      (mapTwo .pairCode (.refl _) l)))

end Numerals

/-- Numerical instantiation for raw canonical formulas and arbitrary canonical
witness terms. All read, binder and terminal obligations are internal PRA proofs. -/
def concrete : Scheme := fromTerms Numerals.op Numerals.close


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
