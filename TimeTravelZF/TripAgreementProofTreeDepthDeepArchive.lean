import TimeTravelZF.TripAgreementProofTreeDepthDeepContext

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
open Context (usable)
open Cert (sent)

namespace Saved
def condition (trees k ctx xs : Term n) :=
  Formula.conj (Travel.slot trees k (Env.get trees k)) (Deep.aligned ctx xs (Env.get trees k))

def schema : Formula 4 := condition (.var 0) (.var 1) (.var 2) (.var 3)
def values (trees k ctx xs : Term n) : Fin 4 → Term n :=
  Fin.cases trees (Fin.cases k (Fin.cases ctx (Fin.cases xs Fin.elim0)))
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _
theorem inst (trees k ctx xs : Term n) :
    schema.subst (values trees k ctx xs) = condition trees k ctx xs := by
  simp only [schema,condition,Travel.slot,Env.get,Deep.aligned,Inputs.aligned,size,Inputs.passes,
    Inputs.bad,bundle,pair,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst]
  rfl

def fields : Arguments 2 4 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let saved := L (R (R (R (.proj 0))))
  .cons (.proj 1) (.cons (L (.proj 0)) (.cons (L (R saved)) (.cons (L (R (R saved))) .nil)))

def inspect : Program 2 := .comp (Test.code schema) fields
variable {orig : Term n}
def equation (trees k orig j v pc l w u ctx xs ann refs : Term n) :
    Proof Δ (.eq (.binary inspect (Mixed.item k orig j v pc l w u ctx xs ann refs) trees)
      (.app (Test.code schema) (values trees k ctx xs))) := by
  let item := Mixed.item k orig j v pc l w u ctx xs ann refs
  let ts := Path.binaryArgs item trees
  have a : Proof Δ (.eq (.app (.proj 0) ts) item) := .equation (.proj 0 ts)
  have saved := Path.Copy.L (Path.Copy.R (Path.Copy.R (Path.Copy.R a)))
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values trees k ctx xs) (.equation (.comp _ fields ts)) ?_
  exact consEq (.equation (.proj 1 ts)) (consEq (Path.Copy.L a) (consEq
    (Path.Copy.L (Path.Copy.R saved)) (consEq (Path.Copy.L (Path.Copy.R (Path.Copy.R saved)))
      (fun i => Fin.elim0 i))))

def encode (h : Proof Δ (condition trees k ctx xs)) :
    Proof Δ (Entries.valid inspect trees (Mixed.item k orig j v pc l w u ctx xs ann refs)) := by
  rw [← inst] at h
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

def decode (h : Proof Δ (Entries.valid inspect trees (Mixed.item k orig j v pc l w u ctx xs ann refs))) :
    Proof Δ (condition trees k ctx xs) := by
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans h)

def assign (slot : Proof Δ (Travel.slot trees k cs)) (h : Proof Δ (Deep.aligned ctx xs cs)) :
    Proof Δ (condition trees k ctx xs) := by
  have d := (Inputs.value slot).symmEq
  exact .conjIntro (slot.eqTrans (mapOne .succ d)) (Pages.changePackets d h)

def preserve (cs : Term n) (h : Proof Δ (Entries.valid inspect trees x)) :
    Proof Δ (Entries.valid inspect (snoc trees cs) x) := by
  have e := Support.Check.unpackRow (Δ := Δ) x
  have prior := decode ((mapTwo inspect e (.refl trees)).eqTrans h)
  exact (mapTwo inspect e.symmEq (.refl _)).eqTrans
    (encode (assign (Birth.keep cs (.conjLeft prior)) (.conjRight prior)))

def valid (log trees : Term n) :=
  Formula.conj (.eq (size log) (size trees)) (Entries.allAt inspect log trees)

def append (orig j v pc l w u ann refs : Term n) (old : Proof Δ (valid log trees))
    (live : Proof Δ (Deep.aligned ctx xs cs)) :
    Proof Δ (valid (snoc log (Mixed.item (size log) orig j v pc l w u ctx xs ann refs)) (snoc trees cs)) := by
  have B := Proof.conjLeft old
  have cert := (mapTwo Lists.lookup (.refl (snoc trees cs)) B).eqTrans (Birth.last trees cs)
  exact .conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ B).eqTrans (Birth.length _ _).symmEq))
    (Entries.append (Entries.move (.conjRight old) (fun h => preserve cs h)) (encode (assign cert live)))

def fetch (old : Proof Δ (valid log trees)) (hit : Proof Δ (pointsTo log (size log) f t r)) :
    Proof Δ (Deep.aligned (Links.context r) (Annotation.deps t) (Env.get trees (Links.number r))) := by
  have h := Entries.get (Proof.conjRight old) (Proof.conjLeft (Proof.conjRight hit))
  exact .conjRight (decode (k := Links.number r) (orig := sourceF r) (j := origin t)
    (v := Annotation.pivot t) (pc := counter t) (l := Annotation.left t) (ann := notes r)
    (refs := children r) (w := Annotation.frame t) (u := Annotation.page t) h)
end Saved
end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
