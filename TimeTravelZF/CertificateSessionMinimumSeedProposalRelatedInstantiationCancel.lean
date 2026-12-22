import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationCancelTerm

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

namespace Cancel


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)

open Elevate (num Miss)
open LiftNumber (numP)
open Translation (split lhsLt rhsLt)
open NumberLift (term fixed parts body)
def formRules : Rules false 12 where
  empty m d := by
    intro Γ _
    apply write
    exact .impIntro (.absurd (.impElim (.succNotZero _)
      ((Internal.nodeEq _ _).symmEq.eqTrans (Elevate.readZero.symmEq.eqTrans assumeEq))))
  other d x y h := by
    have e := Elevate.unknownRead (j := _) (Δ := _) (fun i lt => h i (by omega)) (pair x y)
    exact .impIntro (.absurd (.impElim (PRA.under _ (h 11 (by decide)))
      (NumberLift.head ((Proof.logical (.premise .zero)).symmEq.eqTrans (PRA.under _ e)))))
  known m d x y j lt := by
    intro Γ h
    apply write
    by_cases l : j < 5
    · exact .impIntro ((Instantiation.move Numerals.op zeroVar d (NumberLift.low j l _ _)).eqTrans
        (Instantiation.low Numerals.op zeroVar d j l (Script.Scan.headEq _ _)))
    match j with
    | 0 => exact False.elim (by omega)
    | 1 => exact False.elim (by omega)
    | 2 => exact False.elim (by omega)
    | 3 => exact False.elim (by omega)
    | 4 => exact False.elim (by omega)
    | 5 =>
      let A := NumberLift.fixed (joinCode 5 x y)
      have e := NumberLift.parts ((Elevate.read5 x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      exact .impIntro ((Instantiation.move Numerals.op zeroVar d (NumberLift.lift5 _ _ _)).eqTrans
        ((Instantiation.lift5 Numerals.op zeroVar _ _ _).eqTrans
          (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (termAt d e.conjLeft) (.refl _)))))
    | 6 =>
      let A := NumberLift.fixed (joinCode 6 x y)
      have e := NumberLift.parts ((Elevate.read6 x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      exact .impIntro ((Instantiation.move Numerals.op zeroVar d (NumberLift.lift6 _ _ _)).eqTrans
        ((Instantiation.lift6 Numerals.op zeroVar _ _ _).eqTrans
          (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (termAt d e.conjLeft) (termAt d e.conjRight)))))
    | 7 =>
      let A := NumberLift.fixed (joinCode 7 x y)
      have e := NumberLift.parts ((Elevate.read7 x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      exact .impIntro ((Instantiation.move Numerals.op zeroVar d (NumberLift.lift7 _ _ _)).eqTrans
        ((Instantiation.lift7 Numerals.op zeroVar _ _ _).eqTrans
          (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (termAt d e.conjLeft) (termAt d e.conjRight)))))
    | 9 =>
      let A := NumberLift.fixed (joinCode 9 x y)
      have e := NumberLift.parts ((Opening.both x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have l := read ((spec false).usePrior h (WidthScan.less d (lhsLt (.numeral 9) x y)))
      have r := read ((spec false).usePrior h (WidthScan.less d (rhsLt (.numeral 9) x y)))
      exact .impIntro ((Instantiation.move Numerals.op zeroVar d (NumberLift.lift9 _ _ _)).eqTrans
        ((Instantiation.lift9 Numerals.op zeroVar _ _ _).eqTrans
          (mapTwo .nodeCode (.refl _) (mapTwo .pairCode ((PRA.under A l).impElim e.conjLeft)
        ((PRA.under A r).impElim e.conjRight)))))
    | 8 =>
      let A := NumberLift.fixed (joinCode 8 x y)
      have e := NumberLift.body ((Opening.unary 8 (Consistency.form8 (pair x y))).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have u := read ((spec false).usePrior h (WidthScan.less d (rightBound (.numeral 8) (pair x y))))
      exact .impIntro ((Instantiation.move Numerals.op zeroVar d (NumberLift.lift8 _ _)).eqTrans
        ((Instantiation.lift8 Numerals.op zeroVar _ _).eqTrans
          (mapTwo .nodeCode (.refl _) ((PRA.under A u).impElim e))))
    | 10 =>
      let A := NumberLift.fixed (joinCode 10 x y)
      have e := NumberLift.body ((Opening.unary 10 (Consistency.form10 (pair x y))).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have u := read ((spec false).usePrior h (WidthScan.less d (rightBound (.numeral 10) (pair x y))))
      exact .impIntro ((Instantiation.move Numerals.op zeroVar d (NumberLift.lift10 _ _)).eqTrans
        ((Instantiation.lift10 Numerals.op zeroVar _ _).eqTrans
          (mapTwo .nodeCode (.refl _) ((PRA.under A u).impElim e))))
    | 11 =>
      let A := NumberLift.fixed (joinCode 11 x y)
      have e := NumberLift.body ((Opening.unary 11 (Consistency.form11 (pair x y))).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have u := read ((spec false).usePrior h (WidthScan.deeper d (rightBound (.numeral 11) (pair x y))))
      exact .impIntro ((Instantiation.move Numerals.op zeroVar d (NumberLift.lift11 _ _)).eqTrans
        ((Instantiation.lift11 Numerals.op zeroVar _ _).eqTrans
          (mapTwo .nodeCode (.refl _) ((PRA.under A u).impElim e))))
    | j+12 => exact False.elim (by omega)


def formulaAt (d : Term n) (h : Proof Δ (NumberLift.fixed x)) : Proof Δ (.eq (reset x d) x) :=
  (global formRules d x).impElim h

end Cancel

/-- Lifting variables above the first slot and then instantiating at slot
zero restores the original canonical raw formula. -/
def cancelN (reg : Proof Δ (NumberLift.fixed x)) :
    Proof Δ (.eq (concrete.form (NumberFormula.D x .one) .zero (tagTerm 0 .zero)) x) :=
  Cancel.formulaAt .zero reg


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
