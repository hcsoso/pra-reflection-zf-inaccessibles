import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationVariable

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
namespace Terms
def result (k x y w i t : Term n) :=
  Formula.eq (Fusion.closeAt i y t) (Fusion.closeAt i x (substNum Numerals.op w t (plus i k)))
def pre (k x y w t : Term n) :=
  Formula.conj (ShiftLink.reads t k w x y) (NumberLift.term t)
def goal (k x y w i t : Term n) := Formula.imp (pre k x y w t) (result k x y w i t)
def law (m i t : Term n) := goal (fst m) (fst (snd m)) (fst (snd (snd m))) (snd (snd (snd m))) i t
def spec : Spec := ⟨Test.code (law (.var 0) (.var 1) (.var 2))⟩
theorem plain : QuantifierFree (law (.var (n := 3) 0) (.var 1) (.var 2)) :=
  by repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _
theorem sub (m i t : Term n) : (law (.var 0) (.var 1) (.var 2)).subst (Scan.inputs m i t) = law m i t := by
  simp only [law,goal,pre,result,ShiftLink.reads,Env.get,substNum,Term.subst_ternary,SlotMap.reads,SlotMap.args,Inputs.passes,Inputs.bad,NumberLift.term,
    Elevate.num,Consistency.num,Evaluation.raw,Fusion.closeAt,plus,fst,snd,pair,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl
def write (h : Proof Δ (law m i t)) : Proof Δ (spec.claim m i t) := by
  rw [← sub] at h
  exact (Test.correct _ plain).give h
def read (h : Proof Δ (spec.claim m i t)) : Proof Δ (law m i t) := by
  rw [← sub]
  exact (Test.correct _ plain).take h
def call (rd : Proof Δ (ShiftLink.reads g k w x y))
    (h : Proof Δ (goal k x y w i t)) (lt : Proof Δ (Internal.lower g (.unary .succ t)))
    (ok : Proof Δ (NumberLift.term t)) : Proof Δ (result k x y w i t) :=
  h.impElim (.conjIntro (ShiftLink.narrow rd (withinPrev lt)) ok)
def finish (e : Proof Δ (.eq (substNum Numerals.op w t (plus i k)) a))
    (h : Proof Δ (.eq (Fusion.closeAt i y t) (Fusion.closeAt i x a))) :
    Proof Δ (result k x y w i t) :=
  h.eqTrans (mapTwo Library.Partial.closeCode e.symmEq (.refl _))
def variableAt (j : Term n) : Proof Δ (goal k x y w i (tagTerm 0 j)) := by
  let A := pre k x y w (tagTerm 0 j)
  have r : Proof (A :: Δ) A := .logical (.premise .zero)
  exact .impIntro ((Partial.lowEq protectSlot zeroSlot _ _).eqTrans
    (Variable.total r.conjLeft (withinPrev (bodySmaller _ _)) i))
def constant (j : Term n) : Proof Δ (goal k x y w i (tagTerm 1 j)) :=
  .impIntro (finish (Numerals.constant replace _ _ _) ((NumberFormula.literal _ _ _).eqTrans (NumberFormula.literal _ _ _).symmEq))
def successor (h : Proof Δ (goal k x y w i t)) : Proof Δ (goal k x y w i (tagTerm 2 t)) := by
  let A := pre k x y w (tagTerm 2 t)
  have r : Proof (A :: Δ) A := .logical (.premise .zero)
  have ok := NumberLift.body ((NumberLift.succAt t).symmEq.eqTrans r.conjRight)
  have e := call r.conjLeft (PRA.under A h) (bodySmaller _ _) ok
  exact .impIntro (finish (branch2 replace _ _ _) ((NumberFormula.incEq e).eqTrans
    (NumberFormula.incEq (.refl _)).symmEq))
def bin3 (h : Proof Δ (goal k x y w i t)) (q : Proof Δ (goal k x y w i u)) :
    Proof Δ (goal k x y w i (joinCode 3 t u)) := by
  let A := pre k x y w (joinCode 3 t u)
  have r : Proof (A :: Δ) A := .logical (.premise .zero)
  have ok := NumberLift.parts ((NumberLift.plusAt t u).symmEq.eqTrans r.conjRight)
  have a := call r.conjLeft (PRA.under A h) (leftSmaller _ _ _) ok.conjLeft
  have b := call r.conjLeft (PRA.under A q) (rightSmaller _ _ _) ok.conjRight
  exact .impIntro (finish (branch3 replace _ _ _ _) ((NumberFormula.binEq false a b).eqTrans
    (NumberFormula.binEq false (.refl _) (.refl _)).symmEq))
def bin4 (h : Proof Δ (goal k x y w i t)) (q : Proof Δ (goal k x y w i u)) :
    Proof Δ (goal k x y w i (joinCode 4 t u)) := by
  let A := pre k x y w (joinCode 4 t u)
  have r : Proof (A :: Δ) A := .logical (.premise .zero)
  have ok := NumberLift.parts ((NumberLift.timesAt t u).symmEq.eqTrans r.conjRight)
  have a := call r.conjLeft (PRA.under A h) (leftSmaller _ _ _) ok.conjLeft
  have b := call r.conjLeft (PRA.under A q) (rightSmaller _ _ _) ok.conjRight
  exact .impIntro (finish (branch4 replace _ _ _ _) ((NumberFormula.binEq true a b).eqTrans
    (NumberFormula.binEq true (.refl _) (.refl _)).symmEq))
end Terms
end Numerals


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
