import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationAction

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

def step (P : Program 3) : Program 3 :=
  let both := pairCode.apply₂ (lift (fetch Target.l W)) (lift (fetch Target.r W))
  RenameCode.branch 0 (P.apply₃ (lift Target.raw) (lift W) (.proj 2))
    (RenameCode.branch 1 (lift Indexed.X)
      (RenameCode.branch 2 (RenameCode.wrap 2 (lift (fetch Target.raw W)))
        (RenameCode.branch 3 (RenameCode.wrap 3 both) (RenameCode.wrap 4 both))))
def act (P : Program 3) (x d b : Term n) := Ternary.run (step P) b x d

variable (P : Program 3)
def variableAt (x d b : Term n) :
    Proof Δ (.eq (act P (tagTerm 0 x) d b) (.ternary P x d b)) := by
  refine (expose (step P) _ _ _).eqTrans ?_
  refine Ternary.takeTag 0 _ ?_
  exact ternaryComp _ _ _ _ _ (Ternary.liftEq (Ternary.body _ _ _ _ _))
    (Ternary.liftEq (Ternary.depth _ _ _ _)) (.equation (.proj 2 _))
def constant (x d b : Term n) :
    Proof Δ (.eq (act P (tagTerm 1 x) d b) (tagTerm 1 x)) := by
  refine (expose (step P) _ _ _).eqTrans ?_
  refine Ternary.pass (i := 0) (j := 1) (by decide) _ ?_
  refine Ternary.takeTag 1 _ ?_
  exact Ternary.liftEq (src _ _ _ _)
def branch2 (x d b : Term n) :
    Proof Δ (.eq (act P (tagTerm 2 x) d b) (tagTerm 2 (act P x d b))) := by
  refine (expose (step P) _ _ _).eqTrans ?_
  refine Ternary.pass (i := 0) (j := 2) (by decide) _ ?_
  refine Ternary.pass (i := 1) (j := 2) (by decide) _ ?_
  refine Ternary.takeTag 2 _ ?_
  exact Ternary.tagged 2 (Ternary.prior (Ternary.body _ _ _ _ _) (Ternary.depth _ _ _ _)
    (WidthScan.less d (rightBound (.numeral 2) x)))
def branch3 (x y d b : Term n) :
    Proof Δ (.eq (act P (joinCode 3 x y) d b) (joinCode 3 (act P x d b) (act P y d b))) := by
  refine (expose (step P) _ _ _).eqTrans ?_
  refine Ternary.pass (i := 0) (j := 3) (by decide) _ ?_
  refine Ternary.pass (i := 1) (j := 3) (by decide) _ ?_
  refine Ternary.pass (i := 2) (j := 3) (by decide) _ ?_
  refine Ternary.takeTag 3 _ ?_
  exact Ternary.tagged 3 (binaryComp .pairCode _ _ _
    (Ternary.prior (Ternary.left _ _ _ _ _ _) (Ternary.depth _ _ _ _) (WidthScan.less d (Translation.lhsLt (.numeral 3) x y)))
    (Ternary.prior (Ternary.right _ _ _ _ _ _) (Ternary.depth _ _ _ _) (WidthScan.less d (Translation.rhsLt (.numeral 3) x y))))
def branch4 (x y d b : Term n) :
    Proof Δ (.eq (act P (joinCode 4 x y) d b) (joinCode 4 (act P x d b) (act P y d b))) := by
  refine (expose (step P) _ _ _).eqTrans ?_
  refine Ternary.pass (i := 0) (j := 4) (by decide) _ ?_
  refine Ternary.pass (i := 1) (j := 4) (by decide) _ ?_
  refine Ternary.pass (i := 2) (j := 4) (by decide) _ ?_
  refine Ternary.pass (i := 3) (j := 4) (by decide) _ ?_
  exact Ternary.tagged 4 (binaryComp .pairCode _ _ _
    (Ternary.prior (Ternary.left _ _ _ _ _ _) (Ternary.depth _ _ _ _) (WidthScan.less d (Translation.lhsLt (.numeral 4) x y)))
    (Ternary.prior (Ternary.right _ _ _ _ _ _) (Ternary.depth _ _ _ _) (WidthScan.less d (Translation.rhsLt (.numeral 4) x y))))
end Numerals


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
