import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedOpen
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedFormulaCompatible
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.NumberFormula
open Script.Scan Inputs Inputs.Archive Inputs.Archive.Links
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Grid Birth Anchor ObjectWalk
variable {g x y t a b d i j k m r v w : Term n}
set_option maxRecDepth 6800
set_option maxHeartbeats 240000

/-- At depth i in the quoted formula the first i slots are protected.
The remaining slots see the insertion at depth k of the current owner. -/
def protectedSlot (rd : Proof Δ (SlotMap.reads liftIndex g k .zero x y))
    (le : Proof Δ (Internal.lower g j)) (i : Term n) :
    Proof Δ (.eq (Fusion.slots j i x)
      (Fusion.slots (Elevate.bump (plus i k) j) i y)) := by
  refine casesOf (P := Internal.lower j i) (Q := upper j i) (Internal.compare j i) ?_ ?_
  · let P := Internal.lower j i
    have hi : Proof (P :: Δ) P := assumeEq
    have q := SlotMap.freeRead (PRA.under P rd) (PRA.under P le) hi
    exact (Fusion.free x hi).eqTrans ((mapTwo .nodeCode (.refl _) q.conjRight).eqTrans
      (Fusion.free y q.conjLeft).symmEq)
  · let P := upper j i
    have lt : Proof (P :: Δ) P := assumeEq
    have small := PairRange.strictBound lt
    have e := SlotMap.bound liftIndex .zero k lt
    exact (Fusion.bound x small).eqTrans ((Fusion.bound y small).symmEq.eqTrans
      (mapTwo Library.Partial.protectSlot e.symmEq (.refl _)))

def restrictSlots (rd : Proof Δ (SlotMap.reads liftIndex g k .zero x y))
    (le : Proof Δ (Internal.lower g t)) :
    Proof Δ (SlotMap.reads liftIndex t k .zero x y) := by
  apply SlotMap.build
  intro P i b
  exact SlotMap.lookup (PRA.under P rd) (extendBound (PRA.under P le) b)

def initialSlots (g w a : Term n) :
    Proof Δ (SlotMap.reads liftIndex g .zero .zero (Env.nums w)
      (Env.nums (Env.extended true w a))) :=
  SlotMap.change (.refl _) (Proof.conjRight (Env.extendEq true w a)).symmEq
    (SlotMap.lift g .zero (Env.nums w) a)

def nextSlots (a : Term n) (rd : Proof Δ (SlotMap.reads liftIndex g k .zero
    (Env.nums w) (Env.nums v))) (le : Proof Δ (Internal.lower g t)) :
    Proof Δ (SlotMap.reads liftIndex t (.unary .succ k) .zero
      (Env.nums (Env.extended true w a)) (Env.nums (Env.extended true v a))) :=
  SlotMap.change (Proof.conjRight (Env.extendEq true w a)).symmEq
    (Proof.conjRight (Env.extendEq true v a)).symmEq (SlotMap.bind a (restrictSlots rd le))

end TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.NumberFormula
end TimeTravelZF.Aux.Replay.Numeric.Internal
