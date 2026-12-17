import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanRoof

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


namespace Seal.Steps

def entry (s a i : Term n) :=
  boundedEdge s (plus a i) (plus a (.unary .succ i))
def schema : Formula 3 := entry (.var 0) (.var 1) (.var 2)
theorem free : QuantifierFree schema := .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))
def values (s a i : Term n) : Fin 3 → Term n :=
  Fin.cases s (Fin.cases a (Fin.cases i Fin.elim0))
theorem inst (s a i : Term n) :
    schema.subst (values s a i) = entry s a i := by
  simp only [schema,entry,boundedEdge,count,dots,size,Internal.lower,plus,Birth.below,diagram,
    fst,snd,mem,pair,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_one,Term.subst]
  all_goals rfl

def config (s a : Term n) := pair s a
def fields : Arguments 2 3 :=
  let cfg := Program.proj (n := 2) 1
  .cons (leftCode.apply₁ cfg) (.cons (rightCode.apply₁ cfg) (.cons (.proj 0) .nil))
def test : Program 2 := .comp (Test.code schema) fields
def valid (s a k : Term n) := Inputs.passes test k (config s a)
def equation (s a i : Term n) :
    Proof Δ (.eq (.binary test i (config s a)) (.app (Test.code schema) (values s a i))) := by
  let ts := Path.binaryArgs i (config s a)
  have e : Proof Δ (.eq (.app (.proj 1) ts) (config s a)) := .equation (.proj 1 ts)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values s a i) (.equation (.comp _ fields ts)) ?_
  exact consEq (Path.Copy.L e) (consEq (Path.Copy.R e)
    (consEq (.equation (.proj 0 ts)) (fun j => Fin.elim0 j)))

def read (h : Proof Δ (valid s a k)) (lt : Proof Δ (Internal.lower k (.unary .succ i))) :
    Proof Δ (entry s a i) := by
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _).symmEq.eqTrans (Inputs.read h lt))

def give (h : Proof Δ (entry s a i)) :
    Proof Δ (Inputs.ok test i (config s a)) := by
  rw [← inst] at h
  exact (equation _ _ _).eqTrans ((Test.correct _ free).give h)

def shorten (h : Proof Δ (valid s a k)) (lt : Proof Δ (Internal.lower k i)) :
    Proof Δ (valid s a i) :=
  .impElim (Inputs.monotone test i (config s a)
    (.binary .sub k i))
    ((mapTwo (Inputs.check test) lt (.refl _)).eqTrans h)

def draw (N x l : Term n) (h : Proof Δ (valid s a k)) :
    Proof Δ (valid (output N s x l) a k) :=
  Inputs.certify (.impIntro (give (Birth.stable _ _ _ (read (PRA.under _ h) assumeEq))))

def restore (t b d v j z : Term n) (h : Proof Δ (valid s a k)) :
    Proof Δ (valid (result t b d (snd s) v j z) a k) :=
  Inputs.certify (.impIntro (give (Physical.saveOrder _ _ _ _ _ _ (read (PRA.under _ h) assumeEq))))

def paste (b d u v j z : Term n) (h : Proof Δ (valid s a k)) :
    Proof Δ (valid (result s b d u v j z) (plus (width u) a) k) := by
  let t := result s b d u v j z
  let i := Inputs.witness test k (config t (plus (width u) a))
  let P := Internal.lower k (.unary .succ i)
  have old := read (PRA.under P h) assumeEq
  exact Inputs.certify (.impIntro (give (TriggerDraw.shiftEdge (addAssoc _ _ _).symmEq
    (addAssoc _ _ _).symmEq (shiftedEdge _ _ _ _ _ _ old))))

end Seal.Steps
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
