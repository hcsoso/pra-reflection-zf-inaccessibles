import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealInvoke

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

namespace Seal.ArchiveCheck
variable {tape bound more limit : Term n}

variable {orig : Term n}
open Path.Copy (L)

/-- The log item provides the page, while its index selects the trees.
The page must occur in the archive for its birth times to be bounded. -/
def condition (labels tape bound s trees k u ctx xs : Term n) :=
  Formula.conj (Travel.slot trees k (Env.get trees k)) (.conj (mem (fst s) u)
    (Tree.aligned labels tape bound (view s u) ctx xs (Env.get trees k)))

def schema : Formula 9 := condition (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)
def values (labels tape bound s trees k u ctx xs : Term n) : Fin 9 → Term n :=
  Fin.cases labels (Fin.cases tape (Fin.cases bound (Fin.cases s (Fin.cases trees (Fin.cases k (Fin.cases u
    (Fin.cases ctx (Fin.cases xs Fin.elim0))))))))
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _
theorem inst (labels tape bound s trees k u ctx xs : Term n) :
    schema.subst (values labels tape bound s trees k u ctx xs) = condition labels tape bound s trees k u ctx xs := by
  simp only [schema,condition,Travel.slot,Env.get,mem,fst,view,Tree.aligned,Inputs.aligned,
    size,Inputs.passes,Inputs.bad,bundle,pair,Formula.subst,Term.subst_unary,Term.subst_binary,
    Term.subst_zero,Term.subst_one,Term.subst]
  all_goals rfl

def config (labels tape bound s trees : Term n) := pair (pair labels (pair tape bound)) (pair s trees)
def fields : Arguments 2 9 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let saved := L (R (R (R (.proj 0))))
  let data := R (.proj 1)
  let h := L (.proj 1)
  .cons (L h) (.cons (L (R h)) (.cons (R (R h)) (.cons (L data) (.cons (R data) (.cons (L (.proj 0))
    (.cons (L saved) (.cons (L (R saved)) (.cons (L (R (R saved))) .nil))))))))

def inspect : Program 2 := .comp (Test.code schema) fields
def equation (labels tape bound s trees k orig j v pc l w u ctx xs ann refs : Term n) :
    Proof Δ (.eq (.binary inspect (Mixed.item k orig j v pc l w u ctx xs ann refs) (config labels tape bound s trees))
      (.app (Test.code schema) (values labels tape bound s trees k u ctx xs))) := by
  let item := Mixed.item k orig j v pc l w u ctx xs ann refs
  let ts := Path.binaryArgs item (config labels tape bound s trees)
  have a : Proof Δ (.eq (.app (.proj 0) ts) item) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (config labels tape bound s trees)) := .equation (.proj 1 ts)
  have saved := L (Path.Copy.R (Path.Copy.R (Path.Copy.R a)))
  have data := Path.Copy.R b
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values labels tape bound s trees k u ctx xs) (.equation (.comp _ fields ts)) ?_
  have h := L b
  exact consEq (L h) (consEq (L (Path.Copy.R h)) (consEq (Path.Copy.R (Path.Copy.R h)) (consEq (L data) (consEq (Path.Copy.R data) (consEq (L a)
    (consEq (L saved) (consEq (L (Path.Copy.R saved)) (consEq
      (L (Path.Copy.R (Path.Copy.R saved))) (fun i => Fin.elim0 i)))))))))

def encode (h : Proof Δ (condition labels tape bound s trees k u ctx xs)) :
    Proof Δ (Entries.valid inspect (config labels tape bound s trees)
      (Mixed.item k orig j v pc l w u ctx xs ann refs)) := by
  rw [← inst] at h
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

def decode (h : Proof Δ (Entries.valid inspect (config labels tape bound s trees)
    (Mixed.item k orig j v pc l w u ctx xs ann refs))) :
    Proof Δ (condition labels tape bound s trees k u ctx xs) := by
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans h)

def valid (labels tape bound s log trees : Term n) := Formula.conj (.eq (size log) (size trees))
  (Entries.allAt inspect log (config labels tape bound s trees))


end Seal.ArchiveCheck
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
