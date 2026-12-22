import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationNumerals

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

def raiseIndex : Program 3 :=
  RenameCode.wrap 0 (Program.add.apply₂ (.proj 1) (.proj 0))
def raised (b d : Term n) := act raiseIndex b d .zero
def raiseVar (j d : Term n) : Proof Δ (.eq (raised (tagTerm 0 j) d) (tagTerm 0 (plus d j))) :=
  (variableAt raiseIndex j d .zero).eqTrans (binaryComp .nodeCode _ _ (Scan.inputs j d .zero)
    (constantAt 0 _) (binaryComp .add _ _ _ (.equation (.proj 1 _)) (.equation (.proj 0 _))))

def suffix (x k j : Term n) : Proof Δ (.eq (drop (plus k j) x) (drop j (drop k x))) := by
  let l := drop (plus (rise k) (.var 0)) (rise x)
  let r := drop (.var 0) (drop (rise k) (rise x))
  have h : Proof Δ ((Formula.eq l r).instantiate j) := by
    refine eqInd l r j ?_ ?_
    · simp only [l,r,drop,plus,Formula.instantiate,Formula.subst,Term.subst_binary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.drop (addZero _) (.refl _)).eqTrans (Internal.dropZero _).symmEq
    · simp only [l,r,drop,plus,atSuccessor,Formula.subst,Term.subst_binary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.drop (addSucc _ _) (.refl _)).eqTrans ((dropNext _ _).eqTrans
        ((popMap assumeEq).eqTrans (dropNext _ _).symmEq))
  simpa only [l,r,drop,plus,Formula.instantiate,Formula.subst,Term.subst_binary,dropRise,Term.subst,Fin.cases_zero] using h

def raisedRead (i k j x : Term n) :
    Proof Δ (.eq (Fusion.slots (plus (plus i k) j) i x) (tagTerm 0 (Env.get (drop k x) j))) := by
  have eq := addAssoc (Δ := Δ) i k j
  have idx := (mapTwo .sub eq (.refl i)).eqTrans (cancelFirst i _)
  have e := (Env.read (Δ := Δ) x (plus k j)).eqTrans
    ((mapOne .pred (lookupSame (suffix x k j))).eqTrans (Env.read _ _).symmEq)
  exact (Fusion.free x (fitOfGap eq.symmEq)).eqTrans
    (mapTwo .nodeCode (.refl _) ((mapTwo getDefault (.refl _) idx).eqTrans e))

namespace RaiseTerm
def result (k x i t : Term n) :=
  Formula.eq (Fusion.closeAt i x (raised t (plus i k))) (tagTerm 0 (.binary numberValue t (drop k x)))
def goal (k x i t : Term n) := Formula.imp (NumberLift.term t) (result k x i t)
def law (m i t : Term n) := goal (fst m) (snd m) i t
def spec : Spec := ⟨Test.code (law (.var 0) (.var 1) (.var 2))⟩
theorem plain : QuantifierFree (law (.var (n := 3) 0) (.var 1) (.var 2)) :=
  .imp (.eq _ _) (.eq _ _)
theorem sub (m i t : Term n) : (law (.var 0) (.var 1) (.var 2)).subst (Scan.inputs m i t) = law m i t := by
  simp only [law,goal,result,NumberLift.term,Elevate.num,Consistency.num,Evaluation.raw,Fusion.closeAt,
    raised,act,Ternary.run,drop,tagTerm,plus,fst,snd,pair,Formula.subst,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.numeral,Term.subst_zero,Term.subst]
  rfl
def write (h : Proof Δ (law m i t)) : Proof Δ (spec.claim m i t) := by
  rw [← sub] at h
  exact (Test.correct _ plain).give h
def read (h : Proof Δ (spec.claim m i t)) : Proof Δ (law m i t) := by
  rw [← sub]
  exact (Test.correct _ plain).take h

def finish (e : Proof Δ (.eq (raised t (plus i k)) a))
    (h : Proof Δ (.eq (Fusion.closeAt i x a) (tagTerm 0 b)))
    (r : Proof Δ (.eq (.binary numberValue t (drop k x)) b)) : Proof Δ (result k x i t) :=
  (mapTwo Partial.closeCode e (.refl _)).eqTrans (h.eqTrans (mapTwo .nodeCode (.refl _) r.symmEq))
def varAt (j : Term n) : Proof Δ (goal k x i (tagTerm 0 j)) :=
  .impIntro (finish (raiseVar j _) ((Partial.lowEq protectSlot zeroSlot _ _).eqTrans
    (raisedRead _ _ _ _)) (Eval.variableEq _ _))
def zeroAt (j : Term n) : Proof Δ (goal k x i (tagTerm 1 j)) :=
  .impIntro (finish (constant raiseIndex _ _ _) (NumberFormula.literal _ _ _) (Eval.zeroEq _ _))

def successor (h : Proof Δ (goal k x i t)) : Proof Δ (goal k x i (tagTerm 2 t)) := by
  let A := NumberLift.term (tagTerm 2 t)
  have r : Proof (A :: Δ) A := assumeEq
  have ok := NumberLift.body ((NumberLift.succAt t).symmEq.eqTrans r)
  exact .impIntro (finish (branch2 raiseIndex _ _ _)
    (Partial.succEq protectSlot zeroSlot (t := .lit _) ((PRA.under A h).impElim ok)) (Eval.succEq _ _))

def bin3 (h : Proof Δ (goal k x i t)) (q : Proof Δ (goal k x i u)) :
    Proof Δ (goal k x i (joinCode 3 t u)) := by
  let A := NumberLift.term (joinCode 3 t u)
  have r : Proof (A :: Δ) A := assumeEq
  have ok := NumberLift.parts ((NumberLift.plusAt t u).symmEq.eqTrans r)
  exact .impIntro (finish (branch3 raiseIndex _ _ _ _)
    (Partial.binEq protectSlot zeroSlot false (t := .lit _) (u := .lit _)
      ((PRA.under A h).impElim ok.conjLeft) ((PRA.under A q).impElim ok.conjRight))
    (Eval.addEq _ _ _))

def bin4 (h : Proof Δ (goal k x i t)) (q : Proof Δ (goal k x i u)) :
    Proof Δ (goal k x i (joinCode 4 t u)) := by
  let A := NumberLift.term (joinCode 4 t u)
  have r : Proof (A :: Δ) A := assumeEq
  have ok := NumberLift.parts ((NumberLift.timesAt t u).symmEq.eqTrans r)
  exact .impIntro (finish (branch4 raiseIndex _ _ _ _)
    (Partial.binEq protectSlot zeroSlot true (t := .lit _) (u := .lit _)
      ((PRA.under A h).impElim ok.conjLeft) ((PRA.under A q).impElim ok.conjRight))
    (Eval.mulEq _ _ _))

end RaiseTerm
end Numerals


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
