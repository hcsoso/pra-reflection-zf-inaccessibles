import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealGeometryInvoke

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


namespace Seal.GeometryArchive
variable {orig : Term n}
open Path.Copy (L)

/-- The log item provides the page, while its index selects the trees.
The page must occur in the archive for its birth times to be bounded. -/
def condition (labels s trees k u ctx xs : Term n) :=
  Formula.conj (Travel.slot trees k (Env.get trees k)) (.conj (mem (fst s) u)
    (Geometry.aligned labels (view s u) ctx xs (Env.get trees k)))

def schema : Formula 7 := condition (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
def values (labels s trees k u ctx xs : Term n) : Fin 7 → Term n :=
  Fin.cases labels (Fin.cases s (Fin.cases trees (Fin.cases k (Fin.cases u
    (Fin.cases ctx (Fin.cases xs Fin.elim0))))))
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _
theorem inst (labels s trees k u ctx xs : Term n) :
    schema.subst (values labels s trees k u ctx xs) = condition labels s trees k u ctx xs := by
  simp only [schema,condition,Travel.slot,Env.get,mem,fst,view,Geometry.aligned,Inputs.aligned,
    size,Inputs.passes,Inputs.bad,bundle,pair,Formula.subst,Term.subst_unary,Term.subst_binary,
    Term.subst_zero,Term.subst_one,Term.subst]
  all_goals rfl

def config (labels s trees : Term n) := pair labels (pair s trees)
def fields : Arguments 2 7 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let saved := L (R (R (R (.proj 0))))
  let data := R (.proj 1)
  .cons (L (.proj 1)) (.cons (L data) (.cons (R data) (.cons (L (.proj 0))
    (.cons (L saved) (.cons (L (R saved)) (.cons (L (R (R saved))) .nil))))))

def inspect : Program 2 := .comp (Test.code schema) fields
def equation (labels s trees k orig j v pc l w u ctx xs ann refs : Term n) :
    Proof Δ (.eq (.binary inspect (Mixed.item k orig j v pc l w u ctx xs ann refs) (config labels s trees))
      (.app (Test.code schema) (values labels s trees k u ctx xs))) := by
  let item := Mixed.item k orig j v pc l w u ctx xs ann refs
  let ts := Path.binaryArgs item (config labels s trees)
  have a : Proof Δ (.eq (.app (.proj 0) ts) item) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (config labels s trees)) := .equation (.proj 1 ts)
  have saved := L (Path.Copy.R (Path.Copy.R (Path.Copy.R a)))
  have data := Path.Copy.R b
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values labels s trees k u ctx xs) (.equation (.comp _ fields ts)) ?_
  exact consEq (L b) (consEq (L data) (consEq (Path.Copy.R data) (consEq (L a)
    (consEq (L saved) (consEq (L (Path.Copy.R saved)) (consEq
      (L (Path.Copy.R (Path.Copy.R saved))) (fun i => Fin.elim0 i)))))))

def encode (h : Proof Δ (condition labels s trees k u ctx xs)) :
    Proof Δ (Entries.valid inspect (config labels s trees)
      (Mixed.item k orig j v pc l w u ctx xs ann refs)) := by
  rw [← inst] at h
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

def decode (h : Proof Δ (Entries.valid inspect (config labels s trees)
    (Mixed.item k orig j v pc l w u ctx xs ann refs))) :
    Proof Δ (condition labels s trees k u ctx xs) := by
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans h)

def valid (labels s log trees : Term n) := Formula.conj (.eq (size log) (size trees))
  (Entries.allAt inspect log (config labels s trees))

end Seal.GeometryArchive
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
