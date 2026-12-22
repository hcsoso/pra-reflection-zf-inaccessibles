import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedFormulaOps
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

namespace Terms
def result (k x y i t : Term n) :=
  Formula.eq (Fusion.closeAt i x t) (Fusion.closeAt i y (.binary numP t (plus i k)))
def pre (k x y t : Term n) :=
  Formula.conj (SlotMap.reads liftIndex t k .zero x y) (NumberLift.term t)
def goal (k x y i t : Term n) := Formula.imp (pre k x y t) (result k x y i t)
def law (m i t : Term n) := goal (fst m) (fst (snd m)) (snd (snd m)) i t
def spec : Spec := ⟨Test.code (law (.var 0) (.var 1) (.var 2))⟩
theorem plain : QuantifierFree (law (.var (n := 3) 0) (.var 1) (.var 2)) :=
  .imp (.conj (.eq _ _) (.eq _ _)) (.eq _ _)
theorem sub (m i t : Term n) : (law (.var 0) (.var 1) (.var 2)).subst (Scan.inputs m i t) = law m i t := by
  simp only [law,goal,pre,result,SlotMap.reads,SlotMap.args,Inputs.passes,Inputs.bad,NumberLift.term,
    Elevate.num,Consistency.num,Evaluation.raw,Fusion.closeAt,plus,fst,snd,pair,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl
def write (h : Proof Δ (law m i t)) : Proof Δ (spec.claim m i t) := by
  rw [← sub] at h
  exact (Test.correct _ plain).give h
def read (h : Proof Δ (spec.claim m i t)) : Proof Δ (law m i t) := by
  rw [← sub]
  exact (Test.correct _ plain).take h
def call (rd : Proof Δ (SlotMap.reads liftIndex g k .zero x y))
    (h : Proof Δ (goal k x y i t)) (lt : Proof Δ (Internal.lower g (.unary .succ t)))
    (ok : Proof Δ (NumberLift.term t)) : Proof Δ (result k x y i t) :=
  h.impElim (.conjIntro (restrictSlots rd (withinPrev lt)) ok)
def finish (e : Proof Δ (.eq (.binary numP t (plus i k)) a))
    (h : Proof Δ (.eq (Fusion.closeAt i x t) (Fusion.closeAt i y a))) :
    Proof Δ (result k x y i t) :=
  h.eqTrans (mapTwo Library.Partial.closeCode e.symmEq (.refl _))
def variableAt (j : Term n) : Proof Δ (goal k x y i (tagTerm 0 j)) := by
  let A := pre k x y (tagTerm 0 j)
  have r : Proof (A :: Δ) A := .logical (.premise .zero)
  have e := protectedSlot r.conjLeft (withinPrev (bodySmaller _ _)) i
  exact .impIntro (finish (bumped j _) ((Partial.lowEq protectSlot zeroSlot _ _).eqTrans
    (e.eqTrans (Partial.lowEq protectSlot zeroSlot _ _).symmEq)))
def constant (j : Term n) : Proof Δ (goal k x y i (tagTerm 1 j)) :=
  .impIntro (finish (NumberLift.oneLift _ _) ((literal _ _ _).eqTrans (literal _ _ _).symmEq))
def successor (h : Proof Δ (goal k x y i t)) : Proof Δ (goal k x y i (tagTerm 2 t)) := by
  let A := pre k x y (tagTerm 2 t)
  have r : Proof (A :: Δ) A := .logical (.premise .zero)
  have ok := NumberLift.body ((NumberLift.succAt t).symmEq.eqTrans r.conjRight)
  have e := call r.conjLeft (PRA.under A h) (bodySmaller _ _) ok
  exact .impIntro (finish (NumberLift.succLift _ _) ((NumberFormula.incEq e).eqTrans
    (NumberFormula.incEq (.refl _)).symmEq))
def bin3 (h : Proof Δ (goal k x y i t)) (q : Proof Δ (goal k x y i u)) :
    Proof Δ (goal k x y i (joinCode 3 t u)) := by
  let A := pre k x y (joinCode 3 t u)
  have r : Proof (A :: Δ) A := .logical (.premise .zero)
  have ok := NumberLift.parts ((NumberLift.plusAt t u).symmEq.eqTrans r.conjRight)
  have a := call r.conjLeft (PRA.under A h) (leftSmaller _ _ _) ok.conjLeft
  have b := call r.conjLeft (PRA.under A q) (rightSmaller _ _ _) ok.conjRight
  exact .impIntro (finish (NumberLift.lift3 _ _ _) ((NumberFormula.binEq false a b).eqTrans
    (NumberFormula.binEq false (.refl _) (.refl _)).symmEq))
def bin4 (h : Proof Δ (goal k x y i t)) (q : Proof Δ (goal k x y i u)) :
    Proof Δ (goal k x y i (joinCode 4 t u)) := by
  let A := pre k x y (joinCode 4 t u)
  have r : Proof (A :: Δ) A := .logical (.premise .zero)
  have ok := NumberLift.parts ((NumberLift.timesAt t u).symmEq.eqTrans r.conjRight)
  have a := call r.conjLeft (PRA.under A h) (leftSmaller _ _ _) ok.conjLeft
  have b := call r.conjLeft (PRA.under A q) (rightSmaller _ _ _) ok.conjRight
  exact .impIntro (finish (NumberLift.lift4 _ _ _) ((NumberFormula.binEq true a b).eqTrans
    (NumberFormula.binEq true (.refl _) (.refl _)).symmEq))
end Terms
end TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.NumberFormula
end TimeTravelZF.Aux.Replay.Numeric.Internal