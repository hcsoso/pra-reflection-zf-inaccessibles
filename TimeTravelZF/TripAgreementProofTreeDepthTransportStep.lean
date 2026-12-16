import TimeTravelZF.TripAgreementProofTreeDepthTransport

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}

namespace Transport
open Context (owner checks)
open Move (form proofAt canonical)
variable {dst : Term n}

def next (D : Extension s dst) (ih : Proof Δ (below N p s log dst c))
    (old : Proof Δ (valid N p s log y f x c)) (ok : Proof Δ (Inspect.ok s c)) :
    Proof Δ (Inspect.ok dst c) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have src := Proof.conjRight (ProofTree.read old)
  have chk := Inspect.read old ok
  have branches := Proof.conjRight chk
  refine (mapTwo (paramCourse Inspect.step) shape (.refl dst)).eqTrans
    (Inspect.make _ _ (.conjIntro (Atomic.keep D (.conjLeft chk))
      (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · let P := Formula.eq (hd f) (.numeral 9)
    have kids := Proof.conjRight (Proof.impElim (PRA.under P (Proof.conjLeft src)) assumeEq)
    have both := Proof.impElim (PRA.under P (Proof.conjLeft branches)) assumeEq
    exact .conjIntro (earlier (PRA.under P ih) (PRA.under P left) (.conjLeft kids) (.conjLeft both))
      (earlier (PRA.under P ih) (PRA.under P right) (.conjRight kids) (.conjRight both))
  · let P := Formula.eq (hd f) (.numeral 10)
    have kid := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight src))) assumeEq
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight kid))
      (.impElim (PRA.under P (.conjLeft (.conjRight branches))) assumeEq)
  · let P := Formula.eq (hd f) (.numeral 11)
    have kid := Proof.impElim (PRA.under P (Proof.conjRight (Proof.conjRight src))) assumeEq
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight kid)
      (.impElim (PRA.under P (.conjRight (.conjRight branches))) assumeEq)

def advance (D : Extension s dst) (ih : Proof Δ (below N p s log dst i)) :
    Proof Δ (below N p s log dst (.unary .succ i)) := by
  let P := sourceAt N p s log i
  have h := branchAssumption (Δ := Δ) P
  have law : Proof Δ (claim N p s log dst i) :=
    .impIntro (next D (PRA.under P ih) (.conjLeft h) (.conjRight h))
  rw [← inst] at law
  exact (Inputs.yes ((testEq _ _ _ _ _ _).eqTrans ((Test.correct _ free).give law))).eqTrans ih

def Raised (s dst : Term n) :=
  Extension (rise s) (rise dst)
variable (D : Raised s dst)
include D

def all (i : Term n) : Proof Δ (below N p s log dst i) := by
  let e := params N p s log dst
  let A := Inputs.passes test (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = params (rise N) (rise p) (rise s) (rise log) (rise dst) := by
        simp only [e,params,config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance D (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def preserve (old : Proof Δ (valid N p s log y f x c)) (ok : Proof Δ (Inspect.ok s c)) :
    Proof Δ (Inspect.ok dst c) :=
  earlier (all D (.unary .succ c)) (withinSelf _) old ok

def rows (old : Proof Δ (checks N p s log y ctx xs cs))
    (guard : Proof Δ (Inspect.aligned s ctx xs cs)) :
    Proof Δ (Inspect.aligned dst ctx xs cs) := by
  refine Inputs.build (.conjLeft guard) (.conjLeft (.conjRight guard)) (.impIntro ?_)
  exact (Inspect.testEq _ _ _ _).eqTrans (preserve D (.conjLeft (Context.take (Inputs.atRow (PRA.under _ old) assumeEq)))
    ((Inspect.testEq _ _ _ _).symmEq.eqTrans (Inputs.atRow (PRA.under _ guard) assumeEq)))
end Transport
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
