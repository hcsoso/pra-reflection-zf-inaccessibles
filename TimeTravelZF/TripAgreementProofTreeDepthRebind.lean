import TimeTravelZF.TripAgreementProofTreeGuardReturn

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
namespace Rebind
open Context (owner checks)
open Move (form proofAt canonical)
open Transport (sourceAt)
open Reframe (run)

def claim (N p s log w c : Term n) :=
  Formula.imp (sourceAt N p s log c) (Inspect.ok s (run w c))
def schema : Formula 6 := claim (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
theorem free : QuantifierFree schema :=
  .imp (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)) (.eq _ _)
theorem inst (N p s log w c : Term n) :
    schema.subst (Reframe.values N p s log w c) = claim N p s log w c := by
  simp only [schema,claim,Reframe.run,sourceAt,owner,Move.form,proofAt,valid,child,ProofTree.stamp,Cert.header,pointer,
    details,node,Inspect.ok,Inspect.value,value,config,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
  rfl

def test : Program 2 := .comp (Test.code schema) Reframe.fields
def below (N p s log w i : Term n) := Inputs.passes test i (Reframe.params N p s log w)

open Path.Copy (L R)
def testEq (N p s log w c : Term n) :
    Proof Δ (.eq (.binary test c (Reframe.params N p s log w))
      (.app (Test.code schema) (Reframe.values N p s log w c))) := by
  let ts := Path.binaryArgs c (Reframe.params N p s log w)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (Reframe.params N p s log w)) := .equation (.proj 1 ts)
  have env := L b
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts Reframe.fields)
    (ys := Reframe.values N p s log w c) (.equation (.comp _ Reframe.fields ts)) ?_
  exact consEq (L env) (consEq (L (Path.Copy.R env)) (consEq (L (Path.Copy.R (Path.Copy.R env))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R env)))
    (consEq (Path.Copy.R b) (consEq a (fun j => Fin.elim0 j))))))

def earlier (ih : Proof Δ (below N p s log w i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c))) (old : Proof Δ (valid N p s log y f x c))
    (ok : Proof Δ (Inspect.ok s c)) : Proof Δ (Inspect.ok s (run w c)) := by
  have law := (Test.correct _ free).take
    ((testEq N p s log w c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at law
  exact .impElim law (.conjIntro (canonical old) ok)

def next (ih : Proof Δ (below N p s log w c))
    (old : Proof Δ (valid N p s log y f x c)) (ok : Proof Δ (Inspect.ok s c)) :
    Proof Δ (Inspect.ok s (run w c)) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have src := Proof.conjRight (ProofTree.read old)
  have chk := Inspect.read old ok
  have branches := Proof.conjRight chk
  refine (mapTwo (paramCourse Inspect.step) (Reframe.runEq w old) (.refl s)).eqTrans
    (Inspect.make _ _ (.conjIntro (.conjLeft chk)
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

def advance (ih : Proof Δ (below N p s log w i)) :
    Proof Δ (below N p s log w (.unary .succ i)) := by
  let P := sourceAt N p s log i
  have h := branchAssumption (Δ := Δ) P
  have law : Proof Δ (claim N p s log w i) :=
    .impIntro (next (PRA.under P ih) (.conjLeft h) (.conjRight h))
  rw [← inst] at law
  exact (Inputs.yes ((testEq _ _ _ _ _ _).eqTrans ((Test.correct _ free).give law))).eqTrans ih

def all (i : Term n) : Proof Δ (below N p s log w i) := by
  let e := Reframe.params N p s log w
  let A := Inputs.passes test (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = Reframe.params (rise N) (rise p) (rise s) (rise log) (rise w) := by
        simp only [e,Reframe.params,config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def preserve (old : Proof Δ (valid N p s log y f x c)) (ok : Proof Δ (Inspect.ok s c)) :
    Proof Δ (Inspect.ok s (run w c)) :=
  earlier (all (.unary .succ c)) (withinSelf _) old ok

end Rebind
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
