import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanUnpack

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
namespace Ledger
variable {labels next flag mark : Term n}
namespace Seal.ReframeCheck
open Context (owner checks)
open Move (form proofAt canonical)

open Reframe (run)

def holds (op : Program 2) (envArg c : Term n) := Formula.eq (.binary op c envArg) .one
variable {envArg : Term n}

def branches (op : Program 2) (envArg f a b : Term n) :=
  Formula.conj (.imp (.eq (hd f) (.numeral 9)) (.conj (holds op envArg a) (holds op envArg b)))
    (.conj (.imp (.eq (hd f) (.numeral 10)) (holds op envArg a))
      (.imp (.eq (hd f) (.numeral 11)) (holds op envArg a)))

structure Rule (op : Program 2) (s envArg : Term n) where
  read : ∀ {Γ : List (Formula n)} {N p log y f x c : Term n},
    Proof Γ (valid N p s log y f x c) → Proof Γ (holds op envArg c) →
    Proof Γ (branches op envArg f (lhs c) (rhs c))
  write : ∀ {Γ : List (Formula n)} {N p log y f x c : Term n} (w : Term n),
    Proof Γ (valid N p s log y f x c) → Proof Γ (holds op envArg c) →
    Proof Γ (branches op envArg f (run w (lhs c)) (run w (rhs c))) →
    Proof Γ (holds op envArg (run w c))

def sourceAt (op : Program 2) (envArg N p s log c : Term n) :=
  Formula.conj (valid N p s log (owner c) (Move.form c) (proofAt c) c) (holds op envArg c)
def claim (op : Program 2) (envArg N p s log w c : Term n) :=
  Formula.imp (sourceAt op envArg N p s log c) (holds op envArg (run w c))
def schema (op : Program 2) : Formula 7 := claim op (.var 6) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
theorem free (op : Program 2) : QuantifierFree (schema op) :=
  .imp (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)) (.eq _ _)
def values (envArg N p s log w c : Term n) : Fin 7 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases w (Fin.cases c (Fin.cases envArg Fin.elim0))))))
theorem inst (op : Program 2) (envArg N p s log w c : Term n) :
    (schema op).subst (values envArg N p s log w c) = claim op envArg N p s log w c := by
  simp only [schema,claim,Reframe.run,sourceAt,owner,Move.form,proofAt,valid,child,ProofTree.stamp,Cert.header,pointer,
    details,node,holds,value,config,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
  rfl

def params (envArg N p s log w : Term n) := pair (config N p s log) (pair w envArg)
def fields : Arguments 2 7 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let b := L (.proj 1)
  .cons (L b) (.cons (L (R b)) (.cons (L (R (R b))) (.cons (R (R (R b)))
    (.cons (L (R (.proj 1))) (.cons (.proj 0) (.cons (R (R (.proj 1))) .nil))))))
def test (op : Program 2) : Program 2 := .comp (Test.code (schema op)) fields
def below (op : Program 2) (envArg N p s log w i : Term n) := Inputs.passes (test op) i (params envArg N p s log w)

open Path.Copy (L R)
def testEq (op : Program 2) (envArg N p s log w c : Term n) :
    Proof Δ (.eq (.binary (test op) c (params envArg N p s log w))
      (.app (Test.code (schema op)) (values envArg N p s log w c))) := by
  let ts := Path.binaryArgs c (params envArg N p s log w)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (params envArg N p s log w)) := .equation (.proj 1 ts)
  have env := L b
  refine Proof.replaceArgs (f := Test.code (schema op)) (xs := argumentTerms ts fields)
    (ys := values envArg N p s log w c) (.equation (.comp _ fields ts)) ?_
  exact consEq (L env) (consEq (L (Path.Copy.R env)) (consEq (L (Path.Copy.R (Path.Copy.R env))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R env)))
    (consEq (L (Path.Copy.R b)) (consEq a (consEq (Path.Copy.R (Path.Copy.R b)) (fun j => Fin.elim0 j)))))))

variable {op : Program 2}

def earlier (ih : Proof Δ (below op envArg N p s log w i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c))) (old : Proof Δ (valid N p s log y f x c))
    (ok : Proof Δ (holds op envArg c)) : Proof Δ (holds op envArg (run w c)) := by
  have law := (Test.correct _ (free op)).take
    ((testEq op envArg N p s log w c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst op] at law
  exact .impElim law (.conjIntro (canonical old) ok)

def inductionStep (H : Rule op s envArg) (ih : Proof Δ (below op envArg N p s log w c))
    (old : Proof Δ (valid N p s log y f x c)) (ok : Proof Δ (holds op envArg c)) :
    Proof Δ (holds op envArg (run w c)) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have src := Proof.conjRight (ProofTree.read old)
  have branches := H.read old ok
  refine H.write w old ok (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))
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

def advance (H : Rule op s envArg) (ih : Proof Δ (below op envArg N p s log w i)) :
    Proof Δ (below op envArg N p s log w (.unary .succ i)) := by
  let P := sourceAt op envArg N p s log i
  have h := branchAssumption (Δ := Δ) P
  have law : Proof Δ (claim op envArg N p s log w i) :=
    .impIntro (inductionStep H (PRA.under P ih) (.conjLeft h) (.conjRight h))
  rw [← inst op] at law
  exact (Inputs.yes ((testEq op _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free op)).give law))).eqTrans ih

def all (H : Rule op (rise s) (rise envArg)) (i : Term n) : Proof Δ (below op envArg N p s log w i) := by
  let e := params envArg N p s log w
  let A := Inputs.passes (test op) (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test op) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = params (rise envArg) (rise N) (rise p) (rise s) (rise log) (rise w) := by
        simp only [e,params,config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance H (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def preserve (H : Rule op (rise s) (rise envArg)) (old : Proof Δ (valid N p s log y f x c)) (ok : Proof Δ (holds op envArg c)) :
    Proof Δ (holds op envArg (run w c)) :=
  earlier (all H (.unary .succ c)) (withinSelf _) old ok

end Seal.ReframeCheck
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
