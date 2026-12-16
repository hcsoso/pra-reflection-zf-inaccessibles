import TimeTravelZF.TripAgreementProofTreeMoveViews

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
namespace Store
open Context (checks)
open Cert.Vault.Special
open Annotation (origin counter)
open Track.Batch
variable {ctx xs cs stack trees ms ann refs pc orig : Term n}

/-- The two archives are addressed by the same immutable log number.
A saved tail includes its own checked certificates and a pointwise
comparison with the packet list used by the original replay. -/
def tail (N p s log w u ctx xs cs ms : Term n) :=
  Formula.conj (checks N p (view s u) log w ctx xs cs) (Context.linked ctx cs ms)
def condition (N p s log stack trees k w u ctx xs : Term n) :=
  Formula.conj (Travel.slot stack k (Env.get stack k))
    (.conj (Travel.slot trees k (Env.get trees k))
      (tail N p s log w u ctx xs (Env.get trees k) (Env.get stack k)))

def config (N p s log stack trees : Term n) := pair (ProofTree.config N p s log) (pair stack trees)
def schema : Formula 11 := condition (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
  (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)
def values (N p s log stack trees k w u ctx xs : Term n) : Fin 11 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases stack (Fin.cases trees
    (Fin.cases k (Fin.cases w (Fin.cases u (Fin.cases ctx (Fin.cases xs Fin.elim0))))))))))
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _
theorem inst (N p s log stack trees k w u ctx xs : Term n) :
    schema.subst (values N p s log stack trees k w u ctx xs) =
      condition N p s log stack trees k w u ctx xs := by
  simp only [schema,condition,Travel.slot,Env.get,tail,checks,Context.linked,aligned,size,Inputs.passes,
    Inputs.bad,bundle,Context.base,ProofTree.config,view,fst,pair,Formula.subst,Term.subst_unary,
    Term.subst_binary,Term.subst_zero,Term.subst]
  rfl

def fields : Arguments 2 11 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let d : Program 2 := .proj 0
  let cfg := L (.proj 1)
  let stacks := R (.proj 1)
  let mid := R (R d)
  let id0 := L mid
  let entry := L (R mid)
  .cons (L cfg) (.cons (L (R cfg)) (.cons (L (R (R cfg))) (.cons (R (R (R cfg)))
    (.cons (L stacks) (.cons (R stacks) (.cons (L d) (.cons (R (R (R (R id0))))
    (.cons (L entry) (.cons (L (R entry)) (.cons (L (R (R entry))) .nil))))))))))
def inspect : Program 2 := .comp (Test.code schema) fields

open Path.Copy (L R)
def equation (N p s log stack trees k orig j v pc l w u ctx xs ann refs : Term n) :
    Proof Δ (.eq (.binary inspect (Mixed.item k orig j v pc l w u ctx xs ann refs)
      (config N p s log stack trees))
      (.app (Test.code schema) (values N p s log stack trees k w u ctx xs))) := by
  let item := Mixed.item k orig j v pc l w u ctx xs ann refs
  let ts := Path.binaryArgs item (config N p s log stack trees)
  have a : Proof Δ (.eq (.app (.proj 0) ts) item) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (config N p s log stack trees)) := .equation (.proj 1 ts)
  have cfg := L b
  have stacks := R b
  have mid := R (R a)
  have ident := L mid
  have entry := L (R mid)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values N p s log stack trees k w u ctx xs) (.equation (.comp _ fields ts)) ?_
  exact consEq (L cfg) (consEq (L (R cfg)) (consEq (L (R (R cfg))) (consEq (R (R (R cfg)))
    (consEq (L stacks) (consEq (R stacks) (consEq (L a) (consEq (R (R (R (R ident))))
    (consEq (L entry) (consEq (L (R entry)) (consEq (L (R (R entry))) (fun i => Fin.elim0 i)))))))))))

def encode (orig j v pc l : Term n) (h : Proof Δ (condition N p s log stack trees k w u ctx xs)) :
    Proof Δ (Entries.valid inspect (config N p s log stack trees) (Mixed.item k orig j v pc l w u ctx xs ann refs)) := by
  rw [← inst] at h
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

def decode (h : Proof Δ (Entries.valid inspect (config N p s log stack trees)
    (Mixed.item k orig j v pc l w u ctx xs ann refs))) :
    Proof Δ (condition N p s log stack trees k w u ctx xs) := by
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans h)
end Store
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
