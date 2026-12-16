import TimeTravelZF.TripAgreementProofTreeDepthInspectCases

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

def sourceAt (N p s log c : Term n) :=
  Formula.conj (valid N p s log (owner c) (Move.form c) (proofAt c) c) (Inspect.ok s c)
def claim (N p s log dst c : Term n) :=
  Formula.imp (sourceAt N p s log c) (Inspect.ok dst c)
def schema : Formula 6 := claim (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
def values (N p s log dst c : Term n) : Fin 6 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases dst (Fin.cases c Fin.elim0)))))
theorem free : QuantifierFree schema :=
  .imp (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)) (.eq _ _)
theorem inst (N p s log dst c : Term n) :
    schema.subst (values N p s log dst c) = claim N p s log dst c := by
  simp only [schema,claim,sourceAt,owner,Move.form,proofAt,valid,child,ProofTree.stamp,Cert.header,pointer,
    details,node,Inspect.ok,Inspect.value,value,config,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
  rfl

def params (N p s log dst : Term n) := pair (config N p s log) dst
def fields : Arguments 2 6 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let b := L (.proj 1)
  .cons (L b) (.cons (L (R b)) (.cons (L (R (R b))) (.cons (R (R (R b)))
    (.cons (R (.proj 1)) (.cons (.proj 0) .nil)))))
def test : Program 2 := .comp (Test.code schema) fields
def below (N p s log dst i : Term n) := Inputs.passes test i (params N p s log dst)

open Path.Copy (L R)
def testEq (N p s log dst c : Term n) :
    Proof Δ (.eq (.binary test c (params N p s log dst))
      (.app (Test.code schema) (values N p s log dst c))) := by
  let ts := Path.binaryArgs c (params N p s log dst)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (params N p s log dst)) := .equation (.proj 1 ts)
  have env := L b
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values N p s log dst c) (.equation (.comp _ fields ts)) ?_
  exact consEq (L env) (consEq (L (Path.Copy.R env)) (consEq (L (Path.Copy.R (Path.Copy.R env))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R env)))
    (consEq (Path.Copy.R b) (consEq a (fun j => Fin.elim0 j))))))

def earlier (ih : Proof Δ (below N p s log dst i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c))) (old : Proof Δ (valid N p s log y f x c))
    (ok : Proof Δ (Inspect.ok s c)) : Proof Δ (Inspect.ok dst c) := by
  have law := (Test.correct _ free).take
    ((testEq N p s log dst c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at law
  exact .impElim law (.conjIntro (canonical old) ok)
end Transport
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
