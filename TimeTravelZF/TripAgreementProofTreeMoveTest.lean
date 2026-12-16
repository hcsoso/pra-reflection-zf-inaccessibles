import TimeTravelZF.TripAgreementProofTreeContextResume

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
namespace Move
open Context (owner usable checks)
variable {dst nextLog ctx xs cs : Term n}

/-- Only the active board and the log vary. The same certificate
header names the same formula, evidence and frame. -/
def form (c : Term n) := fst (hd c)
def proofAt (c : Term n) := fst (snd (hd c))

def canonical (ok : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (valid N p s log (owner c) (form c) (proofAt c) c) := by
  have hdr := (mapOne .leftCode (mapOne .pred (Proof.conjLeft ok))).eqTrans (headEq _ _)
  exact ProofTree.relabel (Context.ownerEq ok).symmEq (Annotation.head hdr).symmEq
    (Annotation.head (Annotation.tail hdr)).symmEq ok

def claim (N p s log dst nextLog c : Term n) :=
  Formula.imp (valid N p s log (owner c) (form c) (proofAt c) c)
    (.eq (value N p dst nextLog c) .one)

def schema : Formula 7 := claim (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
def values (N p s log dst nextLog c : Term n) : Fin 7 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases dst
    (Fin.cases nextLog (Fin.cases c Fin.elim0))))))
theorem free : QuantifierFree schema := .imp (.conj (.eq _ _) (.eq _ _)) (.eq _ _)
theorem inst (N p s log dst nextLog c : Term n) :
    schema.subst (values N p s log dst nextLog c) = claim N p s log dst nextLog c := by
  simp only [schema,claim,owner,form,proofAt,valid,child,ProofTree.stamp,header,pointer,details,node,
    value,config,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst]
  rfl

def params (N p s log dst nextLog : Term n) := pair (config N p s log) (pair dst nextLog)
def fields : Arguments 2 7 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let b := L (.proj 1)
  let e := R (.proj 1)
  .cons (L b) (.cons (L (R b)) (.cons (L (R (R b))) (.cons (R (R (R b)))
    (.cons (L e) (.cons (R e) (.cons (.proj 0) .nil))))))
def test : Program 2 := .comp (Test.code schema) fields
def below (N p s log dst nextLog i : Term n) :=
  Inputs.passes test i (params N p s log dst nextLog)

open Path.Copy (L R)
def testEq (N p s log dst nextLog c : Term n) :
    Proof Δ (.eq (.binary test c (params N p s log dst nextLog))
      (.app (Test.code schema) (values N p s log dst nextLog c))) := by
  let ts := Path.binaryArgs c (params N p s log dst nextLog)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (params N p s log dst nextLog)) := .equation (.proj 1 ts)
  have env := L b
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values N p s log dst nextLog c) (.equation (.comp _ fields ts)) ?_
  exact consEq (L env) (consEq (L (R env)) (consEq (L (R (R env))) (consEq (R (R (R env)))
    (consEq (L (R b)) (consEq (R (R b)) (consEq a (fun j => Fin.elim0 j)))))))

def earlier (ih : Proof Δ (below N p s log dst nextLog i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c))) (old : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (valid N p dst nextLog y f x c) := by
  have law := (Test.correct _ free).take
    ((testEq N p s log dst nextLog c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at law
  exact .conjIntro (.conjLeft old) (.impElim law (canonical old))
end Move
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
