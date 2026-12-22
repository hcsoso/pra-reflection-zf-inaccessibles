import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationScan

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

open Ternary
def step (P : Program 3) : Program 3 :=
  let sub := fun p => P.apply₃ (lift p) (lift W) (.proj 2)
  let nums := pairCode.apply₂ (sub Target.l) (sub Target.r)
  let both := pairCode.apply₂ (lift (fetch Target.l W)) (lift (fetch Target.r W))
  RenameCode.branch 5 (RenameCode.wrap 5 (pairCode.apply₂ (sub Target.l) (lift Target.r)))
    (RenameCode.branch 6 (RenameCode.wrap 6 nums) (RenameCode.branch 7 (RenameCode.wrap 7 nums)
      (RenameCode.branch 8 (RenameCode.wrap 8 (lift (fetch Target.raw W))) (RenameCode.branch 9 (RenameCode.wrap 9 both)
        (RenameCode.branch 10 (RenameCode.wrap 10 (lift (fetch Target.raw W)))
          (RenameCode.branch 11 (RenameCode.wrap 11 (lift (fetch Target.raw (succ.apply₁ W)))) (lift Indexed.X)))))))

def D (P : Program 3) (t x d : Term n) := Ternary.run (step P) t x d
def substNum (P : Program 3) (t x d : Term n) := Term.ternary P x d t

variable (P : Program 3) (t : Term n)
def sub {p : Program 2} (h : Proof Δ (Ternary.two (step P) t p x d a)) :
    Proof Δ (Ternary.three (step P) t (P.apply₃ (lift p) (lift W) (.proj 2)) x d (substNum P t a d)) :=
  ternaryComp P _ _ _ _ (Ternary.liftEq h) (Ternary.liftEq (Ternary.depth _ _ _ _)) (.equation (.proj 2 _))

def lift5 (x y d : Term n) :
    Proof Δ (.eq (D P t (joinCode 5 x y) d) (joinCode 5 (substNum P t x d) y)) := by
  refine (expose (step P) _ _ _).eqTrans ?_
  refine Ternary.takeTag 5 _ ?_
  exact Ternary.tagged 5 (binaryComp .pairCode _ _ _
    (sub P t (Ternary.left _ _ _ _ _ _))
    (Ternary.liftEq (Ternary.right _ _ _ _ _ _)))

def lift6 (x y d : Term n) :
    Proof Δ (.eq (D P t (joinCode 6 x y) d) (joinCode 6 (substNum P t x d) (substNum P t y d))) := by
  refine (expose (step P) _ _ _).eqTrans ?_
  refine Ternary.pass (i := 5) (j := 6) (by decide) _ ?_
  refine Ternary.takeTag 6 _ ?_
  exact Ternary.tagged 6 (binaryComp .pairCode _ _ _
    (sub P t (Ternary.left _ _ _ _ _ _))
    (sub P t (Ternary.right _ _ _ _ _ _)))

def lift7 (x y d : Term n) :
    Proof Δ (.eq (D P t (joinCode 7 x y) d) (joinCode 7 (substNum P t x d) (substNum P t y d))) := by
  refine (expose (step P) _ _ _).eqTrans ?_
  refine Ternary.pass (i := 5) (j := 7) (by decide) _ ?_
  refine Ternary.pass (i := 6) (j := 7) (by decide) _ ?_
  refine Ternary.takeTag 7 _ ?_
  exact Ternary.tagged 7 (binaryComp .pairCode _ _ _
    (sub P t (Ternary.left _ _ _ _ _ _))
    (sub P t (Ternary.right _ _ _ _ _ _)))

def lift8 (x d : Term n) :
    Proof Δ (.eq (D P t (tagTerm 8 x) d) (tagTerm 8 (D P t x d))) := by
  refine (expose (step P) _ _ _).eqTrans ?_
  refine Ternary.pass (i := 5) (j := 8) (by decide) _ ?_
  refine Ternary.pass (i := 6) (j := 8) (by decide) _ ?_
  refine Ternary.pass (i := 7) (j := 8) (by decide) _ ?_
  refine Ternary.takeTag 8 _ ?_
  exact Ternary.tagged 8 (Ternary.prior (Ternary.body _ _ _ _ _) (Ternary.depth _ _ _ _)
    (WidthScan.less d (rightBound (.numeral 8) x)))

def lift9 (x y d : Term n) :
    Proof Δ (.eq (D P t (joinCode 9 x y) d) (joinCode 9 (D P t x d) (D P t y d))) := by
  refine (expose (step P) _ _ _).eqTrans ?_
  refine Ternary.pass (i := 5) (j := 9) (by decide) _ ?_
  refine Ternary.pass (i := 6) (j := 9) (by decide) _ ?_
  refine Ternary.pass (i := 7) (j := 9) (by decide) _ ?_
  refine Ternary.pass (i := 8) (j := 9) (by decide) _ ?_
  refine Ternary.takeTag 9 _ ?_
  exact Ternary.tagged 9 (binaryComp .pairCode _ _ _
    (Ternary.prior (Ternary.left _ _ _ _ _ _) (Ternary.depth _ _ _ _) (WidthScan.less d (Translation.lhsLt (.numeral 9) x y)))
    (Ternary.prior (Ternary.right _ _ _ _ _ _) (Ternary.depth _ _ _ _) (WidthScan.less d (Translation.rhsLt (.numeral 9) x y))))

def lift10 (x d : Term n) :
    Proof Δ (.eq (D P t (tagTerm 10 x) d) (tagTerm 10 (D P t x d))) := by
  refine (expose (step P) _ _ _).eqTrans ?_
  refine Ternary.pass (i := 5) (j := 10) (by decide) _ ?_
  refine Ternary.pass (i := 6) (j := 10) (by decide) _ ?_
  refine Ternary.pass (i := 7) (j := 10) (by decide) _ ?_
  refine Ternary.pass (i := 8) (j := 10) (by decide) _ ?_
  refine Ternary.pass (i := 9) (j := 10) (by decide) _ ?_
  refine Ternary.takeTag 10 _ ?_
  exact Ternary.tagged 10 (Ternary.prior (Ternary.body _ _ _ _ _) (Ternary.depth _ _ _ _)
    (WidthScan.less d (rightBound (.numeral 10) x)))

def lift11 (x d : Term n) :
    Proof Δ (.eq (D P t (tagTerm 11 x) d) (tagTerm 11 (D P t x (.unary .succ d)))) := by
  refine (expose (step P) _ _ _).eqTrans ?_
  refine Ternary.pass (i := 5) (j := 11) (by decide) _ ?_
  refine Ternary.pass (i := 6) (j := 11) (by decide) _ ?_
  refine Ternary.pass (i := 7) (j := 11) (by decide) _ ?_
  refine Ternary.pass (i := 8) (j := 11) (by decide) _ ?_
  refine Ternary.pass (i := 9) (j := 11) (by decide) _ ?_
  refine Ternary.pass (i := 10) (j := 11) (by decide) _ ?_
  refine Ternary.takeTag 11 _ ?_
  exact Ternary.tagged 11 (Ternary.prior (Ternary.body _ _ _ _ _) (unaryComp .succ _ _ (Ternary.depth _ _ _ _))
    (WidthScan.deeper d (rightBound (.numeral 11) x)))



end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
