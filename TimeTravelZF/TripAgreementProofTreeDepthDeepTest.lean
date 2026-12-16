import TimeTravelZF.TripAgreementProofTreeDepthDeep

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
namespace Deep
open Cert.Vault.Correspondence (agreement)
variable {dst : Term n}

namespace CompareTrees
open Context (owner)
open Move (proofAt)
variable {send : Bool}

def image (send : Bool) (k x : Term n) := if send then Cert.sent k x else x

def premise (send : Bool) (N p s log dst k c d : Term n) :=
  Formula.conj (valid N p s log (owner c) (Move.form c) (proofAt c) c)
    (.conj (valid N p dst log (owner d) (Move.form d) (proofAt d) d)
      (.conj (compatible (Move.form c) (Move.form d))
        (.conj (agreement (owner c) (owner d) (Move.form c) (Move.form d))
          (.conj (.eq (proofAt d) (image send k (proofAt c))) (ok c)))))

def claim (send : Bool) (N p s log dst k i : Term n) :=
  Formula.imp (premise send N p s log dst k (fst i) (snd i)) (ok (snd i))

def schema (send : Bool) : Formula 7 :=
  claim send (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)

theorem free (send : Bool) : QuantifierFree (schema send) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

theorem inst (send : Bool) (N p s log dst k i : Term n) :
    (schema send).subst (Move.values N p s log dst k i) = claim send N p s log dst k i := by
  cases send <;>
    simp only [schema,claim,premise,owner,Move.form,proofAt,valid,child,ProofTree.stamp,
      Cert.header,pointer,details,node,ProofTree.value,config,lhs,rhs,hd,tl,pair,fst,snd,
      compatible,Links.shape,Denials.rank,agreement,Library.Partial.Walk.code,Env.nums,
      image,Bool.false_eq_true,ite_false,ite_true,Cert.sent,ok,Deep.value,Formula.subst,
      Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
  all_goals rfl

def test (send : Bool) : Program 2 := .comp (Test.code (schema send)) Move.fields
def below (send : Bool) (N p s log dst k i : Term n) :=
  Inputs.passes (test send) i (Move.params N p s log dst k)

open Path.Copy (L)
def testEq (N p s log dst k c : Term n) :
    Proof Δ (.eq (.binary (test send) c (Move.params N p s log dst k))
      (.app (Test.code (schema send)) (Move.values N p s log dst k c))) := by
  let ts := Path.binaryArgs c (Move.params N p s log dst k)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (Move.params N p s log dst k)) := .equation (.proj 1 ts)
  have env := L b
  refine Proof.replaceArgs (f := Test.code (schema send)) (xs := argumentTerms ts Move.fields)
    (ys := Move.values N p s log dst k c) (.equation (.comp _ Move.fields ts)) ?_
  exact consEq (L env) (consEq (L (Path.Copy.R env)) (consEq (L (Path.Copy.R (Path.Copy.R env))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R env)))
    (consEq (L (Path.Copy.R b)) (consEq (Path.Copy.R (Path.Copy.R b)) (consEq a (fun j => Fin.elim0 j)))))))


def extract (ih : Proof Δ (below send N p s log dst k i))
    (lt : Proof Δ (Internal.lower i (.unary .succ j))) :
    Proof Δ (claim send N p s log dst k j) := by
  rw [← inst]
  exact (Test.correct _ (free send)).take ((testEq _ _ _ _ _ _ _).symmEq.eqTrans (Inputs.read ih lt))
end CompareTrees
end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
