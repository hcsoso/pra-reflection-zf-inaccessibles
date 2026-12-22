import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenRename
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

def bump (d x : Term n) := Term.ternary (underBinders liftIndex) x d .zero
def shiftEq (h : Proof Δ (two p x d a)) : Proof Δ (three (shift p) x d (bump d a)) := by
  let σ := env x d
  let ρ := Scan.inputs a d .zero
  have l := liftEq h
  have r := liftEq (depth (Δ := Δ) x d)
  have f : Proof Δ (.eq (.app (.proj 0) ρ) a) := .equation (.proj 0 ρ)
  have t : Proof Δ (.eq (.app (.proj 1) ρ) d) := .equation (.proj 1 ρ)
  have sl := binaryComp .sub _ _ σ r l
  have sr := binaryComp .sub _ _ ρ t f
  let w := Term.binary .sub d a
  refine casesOf (zeroCases w) ?_ ?_
  · let H := Formula.eq w .zero
    have z : Proof (H :: Δ) (.eq w .zero) := assumeEq
    have e := binaryComp .add _ _ σ l (Proof.equation (.proj 2 σ))
    have b := binaryComp .add _ _ ρ t (binaryComp liftIndex _ _ ρ
      (binaryComp .sub _ _ ρ f t) (.equation (.proj 2 ρ)))
    have j : Proof Δ (.eq (.binary liftIndex (.binary .sub a d) .zero)
        (.unary .succ (.binary .sub a d))) := unaryComp .succ _ _ (.equation (.proj 0 _))
    have c := b.eqTrans ((mapTwo .add (.refl d) j).eqTrans (addSucc _ _))
    have eq := (PRA.under H c).eqTrans (mapOne .succ (withinFromSub z))
    have v := e.eqTrans ((addSucc a .zero).eqTrans (mapOne .succ (addZero a)))
    exact (takeZero _ _ _ σ ((PRA.under H sl).eqTrans z) (PRA.under H v)).eqTrans
      (takeZero _ _ _ ρ ((PRA.under H sr).eqTrans z) eq).symmEq
  · let H := Formula.eq w (.unary .succ (.unary .pred w))
    have z : Proof (H :: Δ) H := assumeEq
    exact (takeSucc _ _ _ σ ((PRA.under H sl).eqTrans z) (PRA.under H l)).eqTrans
      (takeSucc _ _ _ ρ ((PRA.under H sr).eqTrans z) (PRA.under H f)).symmEq

def wrap (j : Nat) (h : Proof Δ (three f x d a)) :
    Proof Δ (three (RenameCode.wrap j f) x d (tagTerm j a)) :=
  binaryComp .nodeCode _ _ (env x d) (constantAt j _) h
def joined (h : Proof Δ (three f x d a)) (k : Proof Δ (three g x d b)) :
    Proof Δ (three (pairCode.apply₂ f g) x d (pair a b)) :=
  binaryComp .pairCode _ _ (env x d) h k
def body (j x d : Term n) : Proof Δ (two Target.raw (cons j x) d x) :=
  MP.right (src _ _)
def left (j x y d : Term n) : Proof Δ (two Target.l (cons j (pair x y)) d x) :=
  (unaryComp .leftCode _ _ (body j _ d)).eqTrans (pairFields.left x y)
def right (j x y d : Term n) : Proof Δ (two Target.r (cons j (pair x y)) d y) :=
  (unaryComp .rightCode _ _ (body j _ d)).eqTrans (pairFields.right x y)
def tail (j x d : Term n) : Proof Δ (three (lift (fetch Target.raw W)) (cons j x) d (run x d)) :=
  prior (body j x d) (depth _ _) (WidthScan.less d (rightBound j x))
def deeper (j x d : Term n) :
    Proof Δ (three (lift (fetch Target.raw (succ.apply₁ W))) (cons j x) d (run x (.unary .succ d))) :=
  prior (body j x d) (unaryComp .succ _ _ (depth _ _)) (WidthScan.deeper d (rightBound j x))
def leftChild (j x y d : Term n) :
    Proof Δ (three (lift (fetch Target.l W)) (cons j (pair x y)) d (run x d)) :=
  prior (left _ _ _ _) (depth _ _) (WidthScan.less d (lhsLt j x y))
def rightChild (j x y d : Term n) :
    Proof Δ (three (lift (fetch Target.r W)) (cons j (pair x y)) d (run y d)) :=
  prior (right _ _ _ _) (depth _ _) (WidthScan.less d (rhsLt j x y))
end Elevate
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer