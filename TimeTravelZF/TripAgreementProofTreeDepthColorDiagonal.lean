import TimeTravelZF.TripAgreementProofTreeDepthColorStart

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
namespace Color
open Ledger (related)

namespace Checked

def schema : Formula 2 := Travel.same (.var 1) (.var 0) (.var 0)
theorem free : QuantifierFree schema := .eq _ _
theorem inst (s i : Term n) : schema.subst (Path.binaryArgs i s) = Travel.same s i i := by
  simp only [schema,Travel.same,Travel.graph,fst,snd,pair,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst]
  all_goals rfl

def test := Test.code schema
def diagonal (s : Term n) := Inputs.passes test (count s) s
def read (h : Proof Δ (diagonal s)) : Diagonal Δ s := by
  intro i lt
  have e : Proof Δ (Travel.same s i i) := by
    rw [← inst]
    exact (Test.correct _ free).take (Inputs.read h lt)
  exact .conjIntro lt (.conjIntro lt (.conjIntro e e))

def give (h : Proof Δ (Travel.same s i i)) : Proof Δ (Inputs.ok test i s) := by
  rw [← inst] at h
  exact (Test.correct _ free).give h

def build (h : ∀ {P : Formula n}, Diagonal (P :: Δ) s) : Proof Δ (diagonal s) :=
  Inputs.certify (.impIntro (give (.conjLeft (.conjRight (.conjRight (h assumeEq))))))

def transfer (ds : Proof Δ (.eq (dots t) (dots s))) (gs : Proof Δ (.eq (graph t) (graph s)))
    (h : Proof Δ (diagonal s)) : Proof Δ (diagonal t) := by
  refine build ?_
  intro P i pos
  have old := read (PRA.under P h) (replaceBound (mapOne Lists.size (PRA.under P ds)) (.refl _) pos)
  have hit := changeMem (PRA.under P gs) (Proof.conjLeft (Proof.conjRight (Proof.conjRight old)))
  exact .conjIntro pos (.conjIntro pos (.conjIntro hit hit))

def move (e : Proof Δ (.eq t s)) (h : Proof Δ (diagonal s)) : Proof Δ (diagonal t) :=
  transfer (mapOne .leftCode (mapOne .rightCode e))
    (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e)))) h

def birth (N s x : Term n) : Proof Δ (diagonal (born N s x)) := by
  refine build ?_
  intro P i pos
  have hit : Proof (P :: Δ) (Travel.same (born N s x) i i) :=
    changeMem ((Birth.graphEq N s x).eqTrans (mapOne .leftCode (Birth.updateEq s x)))
      (Grid.reflexive _ _ (replaceBound (countNext N s x) (.refl _) pos))
  exact .conjIntro pos (.conjIntro pos (.conjIntro hit hit))

end Checked
end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
