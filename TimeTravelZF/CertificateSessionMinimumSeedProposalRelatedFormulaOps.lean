import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedSlots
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

def bumped (j d : Term n) :
    Proof Δ (.eq (.binary numP (tagTerm 0 j) d) (tagTerm 0 (Elevate.bump d j))) := by
  let σ := Assembly.env LiftNumber.numStep (tagTerm 0 j) d
  let ρ := Scan.inputs j d .zero
  have l := Scan.MP.right (sourceAt (Δ := Δ) LiftNumber.numStep (tagTerm 0 j) d)
  have r := depthAt (Δ := Δ) LiftNumber.numStep (tagTerm 0 j) d
  have f : Proof Δ (.eq (.app (.proj 0) ρ) j) := .equation (.proj 0 ρ)
  have t : Proof Δ (.eq (.app (.proj 1) ρ) d) := .equation (.proj 1 ρ)
  have sl := binaryComp .sub _ _ σ r l
  have sr := binaryComp .sub _ _ ρ t f
  refine (unfoldAt LiftNumber.numStep _ _).eqTrans (branchHit _ 0 (binaryComp .nodeCode _ _ σ
    (.equation (.zero σ)) ?_))
  let w := Term.binary .sub d j
  refine casesOf (zeroCases w) ?_ ?_
  · let H := Formula.eq w .zero
    have z : Proof (H :: Δ) (.eq w .zero) := assumeEq
    have b := binaryComp .add _ _ ρ t (binaryComp liftIndex _ _ ρ
      (binaryComp .sub _ _ ρ f t) (.equation (.proj 2 ρ)))
    have a : Proof Δ (.eq (.binary liftIndex (.binary .sub j d) .zero)
        (.unary .succ (.binary .sub j d))) := unaryComp .succ _ _ (.equation (.proj 0 _))
    have c := b.eqTrans ((mapTwo .add (.refl d) a).eqTrans (addSucc _ _))
    have eq := (PRA.under H c).eqTrans (mapOne .succ (withinFromSub z))
    exact (takeZero _ _ _ σ ((PRA.under H sl).eqTrans z)
      (unaryComp .succ _ σ (PRA.under H l))).eqTrans
      (takeZero _ _ _ ρ ((PRA.under H sr).eqTrans z) eq).symmEq
  · let H := Formula.eq w (.unary .succ (.unary .pred w))
    have z : Proof (H :: Δ) H := assumeEq
    exact (takeSucc _ _ _ σ ((PRA.under H sl).eqTrans z) (PRA.under H l)).eqTrans
      (takeSucc _ _ _ ρ ((PRA.under H sr).eqTrans z) (PRA.under H f)).symmEq
def incEq (h : Proof Δ (.eq (Fusion.closeAt i x t) a)) :
    Proof Δ (.eq (Fusion.closeAt i x (tagTerm 2 t)) (Fusion.incAt a)) := by
  have k := Partial.index (Δ := Δ) protectSlot zeroSlot 2 t (pair i x)
  have u := Partial.get (Partial.data (Δ := Δ) protectSlot zeroSlot 2 t (pair i x)) (bodySmaller _ _)
  exact (courseEquation (Partial.step protectSlot zeroSlot) _ _).eqTrans
    (skipLt 1 1 _ k (skipLt 2 0 _ k (takeLt 2 _ k (Fusion.incOut (u.eqTrans h)))))
def binEq (mul : Bool) (h : Proof Δ (.eq (Fusion.closeAt i x t) a))
    (q : Proof Δ (.eq (Fusion.closeAt i x u) b)) :
    Proof Δ (.eq (Fusion.closeAt i x (joinCode (Partial.key mul) t u)) (Fusion.binAt mul a b)) := by
  let z := pair i x
  let ys := Partial.inputs protectSlot zeroSlot (joinCode (Partial.key mul) t u) z
  have k := Partial.index (Δ := Δ) protectSlot zeroSlot (Partial.key mul) (pair t u) z
  have p := Partial.data (Δ := Δ) protectSlot zeroSlot (Partial.key mul) (pair t u) z
  have l := Partial.get ((unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)) (leftSmaller _ _ _)
  have r := Partial.get ((unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)) (rightSmaller _ _ _)
  have out := Fusion.binOut mul (l.eqTrans h) (r.eqTrans q)
  refine (courseEquation (Partial.step protectSlot zeroSlot) _ z).eqTrans ?_
  cases mul
  · exact skipLt 1 2 _ k (skipLt 2 1 _ k (skipLt 3 0 _ k (takeLt 3 _ k out)))
  · exact skipLt 1 3 _ k (skipLt 2 2 _ k (skipLt 3 1 _ k (skipLt 4 0 _ k out)))
def literal (i x t : Term n) :
    Proof Δ (.eq (Fusion.closeAt i x (tagTerm 1 t)) (tagTerm 0 .zero)) :=
  (Partial.highEq protectSlot zeroSlot t (pair i x)).eqTrans
    (fixedEq 0 (.equation (.zero (Scan.slots t (pair i x)))))

end TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.NumberFormula
end TimeTravelZF.Aux.Replay.Numeric.Internal