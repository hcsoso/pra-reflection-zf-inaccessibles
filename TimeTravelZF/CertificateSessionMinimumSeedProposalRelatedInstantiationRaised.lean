import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationRaise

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
namespace RaiseTerm
def empty (m i : Term n) : spec.Case m i .zero := by
  intro Γ _
  apply RaiseTerm.write
  let H := NumberLift.term (n := n) .zero
  have r : Proof (H :: Γ) H := .logical (.premise .zero)
  exact .impIntro (.absurd (.impElim (.succNotZero _)
    ((Internal.nodeEq _ _).symmEq.eqTrans (NumberLift.readEmpty.symmEq.eqTrans r))))
def other (m i x y : Term n) (no : Elevate.Miss Δ j 5) :
    Proof Δ (spec.claim m i (Translation.split j x y)) := by
  apply RaiseTerm.write
  let H := NumberLift.term (Translation.split j x y)
  have r : Proof (H :: Δ) H := .logical (.premise .zero)
  exact .impIntro (.absurd (.impElim (PRA.under _ (no 4 (by decide)))
    (NumberLift.head (r.symmEq.eqTrans (PRA.under _ (NumberLift.readOther no x y))))))
def known (m d x y : Term n) (j : Nat) (lt : j < 5) :
    spec.Case m d (joinCode j x y) := by
  intro Γ h
  apply RaiseTerm.write
  match j with
  | 0 => exact varAt _
  | 1 => exact zeroAt _
  | 2 => exact successor (RaiseTerm.read (spec.usePrior h (WidthScan.less d (rightBound (.numeral 2) (pair x y)))))
  | 3 =>
    exact bin3 (RaiseTerm.read (spec.usePrior h (WidthScan.less d (Translation.lhsLt (.numeral 3) x y))))
      (RaiseTerm.read (spec.usePrior h (WidthScan.less d (Translation.rhsLt (.numeral 3) x y))))
  | 4 =>
    exact bin4 (RaiseTerm.read (spec.usePrior h (WidthScan.less d (Translation.lhsLt (.numeral 4) x y))))
      (RaiseTerm.read (spec.usePrior h (WidthScan.less d (Translation.rhsLt (.numeral 4) x y))))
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
    exact RaiseTerm.other m d x y no
termination_by 5 - k


def localRule : spec.Local :=
  spec.assemble empty
    (fun m d j x y Γ => search m d j x y 0 (by decide) Γ (fun _ lt => False.elim (by omega)))

end RaiseTerm

def closeRaised (k x i : Term n) (reg : Proof Δ (NumberLift.term b)) :
    Proof Δ (RaiseTerm.result k x i b) := by
  have h := RaiseTerm.read (RaiseTerm.spec.prove (Δ := Δ) RaiseTerm.localRule (pair k x) i b)
  have a := pairFields.left (Γ := Δ) k x
  have c := pairFields.right (Γ := Δ) k x
  have e := mapThree (Ternary.scan (step raiseIndex)) (Proof.refl b)
    (mapTwo .add (Proof.refl i) a) (Proof.refl .zero)
  exact (mapTwo Partial.closeCode e.symmEq (mapTwo .pairCode (.refl _) c.symmEq)).eqTrans
    ((h.impElim reg).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo numberValue (.refl _) (mapTwo Lists.drop a c))))
end Numerals


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
