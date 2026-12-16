import TimeTravelZF.TripAgreementProofTreeDepthTruthContext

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

namespace Truth
open Library.Partial.Walk (code opened)
open Cert.Vault.Correspondence (agreement)

namespace ArchiveCheck
def schema : Formula 3 := checked (.var 0) (.var 1) (.var 2) (.var 2)
theorem free : QuantifierFree schema :=
  .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))
theorem inst (w ctx xs : Term n) :
    schema.subst (vals w ctx xs) = checked w ctx xs xs := by
  simp only [schema,checked,Inputs.aligned,size,Inputs.passes,Inputs.bad,bundle,pair,Formula.subst,
    Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst]
  rfl

def inspect : Program 2 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let mid := R (R (.proj 0))
  let id0 := L mid
  let saved := L (R mid)
  (Test.code schema).apply₃ (R (R (R (R id0)))) (L (R saved)) (L (R (R saved)))

variable {orig : Term n}
def equation (k orig j v pc l w u ctx xs ann refs : Term n) :
    Proof Δ (.eq (.binary inspect (Mixed.item k orig j v pc l w u ctx xs ann refs) .zero)
      (.app (Test.code schema) (vals w ctx xs))) := by
  let item := Mixed.item k orig j v pc l w u ctx xs ann refs
  let ts := Path.binaryArgs item .zero
  have a : Proof Δ (.eq (.app (.proj 0) ts) item) := .equation (.proj 0 ts)
  have mid := Path.Copy.R (Path.Copy.R a)
  have ident := Path.Copy.L mid
  have saved := Path.Copy.L (Path.Copy.R mid)
  exact ternaryComp (Test.code schema) _ _ _ ts
    (Path.Copy.R (Path.Copy.R (Path.Copy.R (Path.Copy.R ident))))
    (Path.Copy.L (Path.Copy.R saved)) (Path.Copy.L (Path.Copy.R (Path.Copy.R saved)))

def all (log : Term n) := Entries.allAt inspect log .zero

def append (k orig j v pc l u ann refs : Term n) (old : Proof Δ (all log))
    (cur : Proof Δ (checked w ctx xs xs)) :
    Proof Δ (all (snoc log (Mixed.item k orig j v pc l w u ctx xs ann refs))) := by
  rw [← inst] at cur
  exact Entries.append old ((equation _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give cur))

def fetch (old : Proof Δ (all log)) (hit : Proof Δ (pointsTo log (size log) f t r)) :
    Proof Δ (checked (Annotation.frame t) (Links.context r) (Annotation.deps t) (Annotation.deps t)) := by
  have h := Entries.get old (Proof.conjLeft (Proof.conjRight hit))
  rw [← inst]
  exact (Test.correct _ free).take ((equation (Links.number r) (sourceF r) (origin t)
    (Annotation.pivot t) (counter t) (Annotation.left t) _ (Annotation.page t) _ _ (notes r)
    (children r)).symmEq.eqTrans h)
end ArchiveCheck
end Truth
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
