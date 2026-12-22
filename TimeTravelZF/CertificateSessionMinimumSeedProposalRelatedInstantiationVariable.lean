import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationWalkAgreement
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationReplace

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

namespace Variable
def made (j b i k x : Term n) := Fusion.closeAt i x (substNum Numerals.op b (tagTerm 0 j) (plus i k))
def atVar (h : Proof Δ (.eq (.ternary replace j (plus i k) b) (tagTerm 0 d))) (x : Term n) :
    Proof Δ (.eq (made j b i k x) (Fusion.slots d i x)) :=
  (mapTwo Partial.closeCode ((variableAt replace _ _ _).eqTrans h) (.refl _)).eqTrans
    (Partial.lowEq protectSlot zeroSlot _ _)

variable (rd : Proof Δ (ShiftLink.reads g k b x y)) (le : Proof Δ (Internal.lower g j))
include rd le

def below (h : Proof Δ (upper j (plus i k))) :
    Proof Δ (.eq (Fusion.slots j i y) (made j b i k x)) := by
  have e := NumberFormula.protectedSlot rd.conjLeft le i
  have eq := Rename.fixedSlot liftIndex .zero h
  exact (mapTwo protectSlot eq.symmEq (.refl _)).eqTrans
    (e.symmEq.eqTrans (atVar (near _ h) _).symmEq)

def above (h : Proof Δ (upper (plus i k) j)) :
    Proof Δ (.eq (Fusion.slots j i y) (made j b i k x)) := by
  let d := plus i k
  let m := plus d (.binary .sub j (.unary .succ d))
  have eq : Proof Δ (.eq (.unary .succ m) j) :=
    (succAdd _ _).symmEq.eqTrans (PairRange.strictBound h)
  have lower := fitOfGap (Proof.refl (Δ := Δ) m)
  have small := withinPrev (replaceBound (.refl _) eq.symmEq le)
  have e := NumberFormula.protectedSlot rd.conjLeft small i
  have bump := (Rename.shiftFree .zero lower).eqTrans eq
  have pred := (mapOne .pred eq.symmEq).eqTrans (predSucc _)
  exact (mapTwo protectSlot bump.symmEq (.refl _)).eqTrans
    (e.symmEq.eqTrans ((mapTwo protectSlot pred.symmEq (.refl _)).eqTrans (atVar (far _ h) _).symmEq))

omit le in
def hit (h : Proof Δ (.eq j (plus i k))) :
    Proof Δ (.eq (Fusion.slots j i y) (made j b i k x)) := by
  have atK := (mapTwo .sub h (.refl i)).eqTrans (cancelFirst _ _)
  have e := (Fusion.free y (fitOfGap h.symmEq)).eqTrans
    (mapTwo .nodeCode (.refl _) ((mapTwo getDefault (.refl _) atK).eqTrans rd.conjRight.conjRight))
  have v := (variableAt replace j (plus i k) b).eqTrans
    ((mapThree replace h (.refl _) (.refl _)).eqTrans (same b _))
  exact e.eqTrans ((closeRaised k x i rd.conjRight.conjLeft).symmEq.eqTrans
    (mapTwo Partial.closeCode v.symmEq (.refl _)))

def total (i : Term n) :
    Proof Δ (.eq (Fusion.slots j i y) (made j b i k x)) := by
  let d := plus i k
  refine casesOf (P := Internal.lower j d) (Q := upper j d) (Internal.compare _ _) ?_
    (below (PRA.under _ rd) (PRA.under _ le) assumeEq)
  have r := PRA.under (Internal.lower j d) rd
  have l := PRA.under (Internal.lower j d) le
  refine casesOf (P := Internal.lower d j) (Q := upper d j) (Internal.compare _ _) ?_
    (above (PRA.under _ r) (PRA.under _ l) assumeEq)
  exact hit (PRA.under _ r) (PairRange.antisymm (.logical (.premise (.succ .zero))) assumeEq)

end Variable
end Numerals


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
