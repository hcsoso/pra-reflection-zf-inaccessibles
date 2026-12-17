import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullReturn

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

namespace Seal.TapeGeometry
open Path.Copy (L)
variable {tape more bound e : Term n}

def row (labels s z : Term n) :=
  let b := snd (rhs z)
  Formula.imp (nonzeroTerm z) (Geometry.ok labels (view s (fst b)) (snd (snd (snd b))))

def schema : Formula 3 := row (.var 0) (.var 1) (.var 2)
def values (labels s z : Term n) : Fin 3 → Term n :=
  Fin.cases labels (Fin.cases s (Fin.cases z Fin.elim0))

theorem free : QuantifierFree schema := .imp (.imp (.eq _ _) .falsum) (.eq _ _)

theorem inst (labels s z : Term n) :
    schema.subst (values labels s z) = row labels s z := by
  simp only [schema,row,nonzeroTerm,Formula.neg,Geometry.ok,Geometry.value,view,rhs,tl,fst,snd,
    pair,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst]
  all_goals rfl

def fields : Arguments 2 3 :=
  .cons (leftCode.apply₁ (.proj 1)) (.cons (rightCode.apply₁ (.proj 1)) (.cons (.proj 0) .nil))

def inspect : Program 2 := .comp (Test.code schema) fields

def equation (labels s z : Term n) :
    Proof Δ (.eq (.binary inspect z (pair labels s)) (.app (Test.code schema) (values labels s z))) := by
  let ts := Path.binaryArgs z (pair labels s)
  have a : Proof Δ (.eq (.app (.proj 0) ts) z) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (pair labels s)) := .equation (.proj 1 ts)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values labels s z) (.equation (.comp _ fields ts)) ?_
  exact consEq (L b) (consEq (Path.Copy.R b) (consEq a (fun i => Fin.elim0 i)))

def encode (h : Proof Δ (row labels s z)) :
    Proof Δ (Entries.valid inspect (pair labels s) z) := by
  rw [← inst] at h
  exact (equation _ _ _).eqTrans ((Test.correct _ free).give h)

def decode (h : Proof Δ (Entries.valid inspect (pair labels s) z)) :
    Proof Δ (row labels s z) := by
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _).symmEq.eqTrans h)

def valid (labels tape s : Term n) := Entries.allAt inspect tape (pair labels s)

def change (page : Proof Δ (.eq u v)) (tree : Proof Δ (.eq c d))
    (h : Proof Δ (Geometry.ok labels (view s v) d)) : Proof Δ (Geometry.ok labels (view s u) c) :=
  (mapTwo (paramCourse Geometry.step) tree
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) page))).eqTrans h

def lookup (old : Proof Δ (valid labels tape s)) (h : Proof Δ (check s tape bound i j e)) :
    Proof Δ (Geometry.ok labels (view s (Records.savedPage s tape e)) (Records.savedTree s tape e)) := by
  have hit := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight h)))
  have prior := Proof.impElim (decode (Entries.get old hit)) (nodeLive _ _)
  have eq := tailEq (Δ := Δ) (.numeral 1)
    (pair (Records.tick s e) (pair (snd (rhs e)) (content tape (Records.tick s e))))
  have block := Annotation.tail (Annotation.tail eq)
  exact change (mapOne .leftCode block).symmEq
    (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode block))).symmEq prior

end Seal.TapeGeometry
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
