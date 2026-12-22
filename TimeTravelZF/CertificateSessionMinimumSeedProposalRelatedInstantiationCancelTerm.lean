import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationCancelRules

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

def varEq (e : Proof Δ (.eq (Elevate.bump (.unary .succ d) j) i))
    (hit : Proof Δ (.eq (.ternary Numerals.replace i d zeroVar) (tagTerm 0 j))) :
    Proof Δ (.eq (restore (tagTerm 0 j) d) (tagTerm 0 j)) :=
  (mapThree Numerals.op ((NumberFormula.bumped _ _).eqTrans (mapTwo .nodeCode (.refl _) e))
    (.refl _) (.refl _)).eqTrans ((Numerals.variableAt Numerals.replace _ _ _).eqTrans hit)

def variableAt (j d : Term n) :
    Proof Δ (.eq (restore (tagTerm 0 j) d) (tagTerm 0 j)) := by
  refine casesOf (P := Internal.lower j d) (Q := upper j d) (Internal.compare _ _) ?_ ?_
  · refine casesOf (P := Internal.lower d j) (Q := upper d j) (Internal.compare _ _) ?_ ?_
    · have le : Proof (Internal.lower d j :: Internal.lower j d :: Δ) (Internal.lower d j) := assumeEq
      have eq := PairRange.antisymm le (.logical (.premise (.succ .zero)))
      exact varEq ((Rename.fixedSlot liftIndex .zero (toUpper (incBound le))).eqTrans eq.symmEq)
        ((Numerals.same _ _).eqTrans ((Numerals.raiseVar _ _).eqTrans
          (mapTwo .nodeCode (.refl _) ((addZero _).eqTrans eq))))
    · have lt : Proof (upper d j :: Internal.lower j d :: Δ) (upper d j) := assumeEq
      have le : Proof (upper d j :: Internal.lower j d :: Δ) (Internal.lower j d) :=
        .logical (.premise (.succ .zero))
      exact varEq (Rename.shiftFree .zero (PairRange.strictBound lt))
        ((Numerals.far _ (toUpper (incBound le))).eqTrans (mapTwo .nodeCode (.refl _) (predSucc _)))
  · have lt : Proof (upper j d :: Δ) (upper j d) := assumeEq
    exact varEq (Rename.fixedSlot liftIndex .zero
      (toUpper (incBound (withinPrev (PairRange.strictBound lt))))) (Numerals.near _ lt)

def termRules : Rules true 5 where
  empty m d := by
    intro Γ _
    apply write
    exact .impIntro (.absurd (.impElim (.succNotZero _)
      ((Internal.nodeEq _ _).symmEq.eqTrans (NumberLift.readEmpty.symmEq.eqTrans assumeEq))))
  other d x y h := by
    exact .impIntro (.absurd (.impElim (PRA.under _ (h 4 (by decide)))
      (NumberLift.head ((Proof.logical (.premise .zero)).symmEq.eqTrans (PRA.under _ (NumberLift.readOther h x y))))))
  known m d x y j lt := by
    intro Γ h
    apply write
    match j with
    | 0 => exact .impIntro (variableAt _ _)
    | 1 => exact .impIntro ((mapThree Numerals.op (NumberLift.oneLift _ _) (.refl _) (.refl _)).eqTrans
        (Numerals.constant Numerals.replace _ _ _))
    | 2 =>
      let A := NumberLift.term (joinCode 2 x y)
      have e := NumberLift.body ((NumberLift.succAt (pair x y)).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have u := read ((spec true).usePrior h (WidthScan.less d (rightBound (.numeral 2) (pair x y))))
      exact .impIntro ((mapThree Numerals.op (NumberLift.succLift _ _) (.refl _) (.refl _)).eqTrans
        ((Numerals.branch2 Numerals.replace _ _ _).eqTrans
          (mapTwo .nodeCode (.refl _) ((PRA.under A u).impElim e))))
    | 3 =>
      let A := NumberLift.term (joinCode 3 x y)
      have e := NumberLift.parts ((NumberLift.plusAt x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have l := read ((spec true).usePrior h (WidthScan.less d (lhsLt (.numeral 3) x y)))
      have r := read ((spec true).usePrior h (WidthScan.less d (rhsLt (.numeral 3) x y)))
      exact .impIntro ((mapThree Numerals.op (NumberLift.lift3 _ _ _) (.refl _) (.refl _)).eqTrans
        ((Numerals.branch3 Numerals.replace _ _ _ _).eqTrans (mapTwo .nodeCode (.refl _)
          (mapTwo .pairCode ((PRA.under A l).impElim e.conjLeft) ((PRA.under A r).impElim e.conjRight)))))
    | 4 =>
      let A := NumberLift.term (joinCode 4 x y)
      have e := NumberLift.parts ((NumberLift.timesAt x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have l := read ((spec true).usePrior h (WidthScan.less d (lhsLt (.numeral 4) x y)))
      have r := read ((spec true).usePrior h (WidthScan.less d (rhsLt (.numeral 4) x y)))
      exact .impIntro ((mapThree Numerals.op (NumberLift.lift4 _ _ _) (.refl _) (.refl _)).eqTrans
        ((Numerals.branch4 Numerals.replace _ _ _ _).eqTrans (mapTwo .nodeCode (.refl _)
          (mapTwo .pairCode ((PRA.under A l).impElim e.conjLeft) ((PRA.under A r).impElim e.conjRight)))))
    | j+5 => exact False.elim (by omega)

def termAt (d : Term n) (ok : Proof Δ (NumberLift.term x)) : Proof Δ (.eq (restore x d) x) :=
  (global termRules d x).impElim ok

end Cancel


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
