import TimeTravelZF.TripAgreementProofTreeDepthColorGrid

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

def endpoints (s i j : Term n) :=
  Formula.conj (validAt (count s) i) (.conj (validAt (count s) j) (related s i s j))
def schema : Formula 2 := endpoints (.var 1) (fst (.var 0)) (snd (.var 0))
theorem free : QuantifierFree schema :=
  .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
theorem inst (s x : Term n) :
    schema.subst (Path.binaryArgs x s) = endpoints s (fst x) (snd x) := by
  simp only [schema,endpoints,validAt,count,size,dots,Internal.lower,related,Ledger.flagAt,
    Ledger.timeAt,Ledger.point,Env.get,Travel.stamp,fst,snd,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst]
  all_goals rfl

def test := Test.code schema
def valid (s g : Term n) := Entries.allAt test g s

def read (h : Proof Δ (valid s g)) (hit : Proof Δ (mem g x)) :
    Proof Δ (endpoints s (fst x) (snd x)) := by
  rw [← inst]
  exact (Test.correct _ free).take (Entries.get h (Reindex.search hit))

def cast (e : Proof Δ (.eq i a)) (d : Proof Δ (.eq j b))
    (h : Proof Δ (endpoints s i j)) : Proof Δ (endpoints s a b) :=
  .conjIntro (replaceBound (.refl _) (mapOne .succ e) (.conjLeft h))
    (.conjIntro (replaceBound (.refl _) (mapOne .succ d) (.conjLeft (.conjRight h)))
      (Ledger.transitive (Ledger.reflex _ e.symmEq)
        (Ledger.transitive (.conjRight (.conjRight h)) (Ledger.reflex _ d))))

def pairRead (h : Proof Δ (valid s g)) (hit : Proof Δ (mem g (pair i j))) :
    Proof Δ (endpoints s i j) :=
  cast (pairFields.left _ _) (pairFields.right _ _) (read h hit)

def give (h : Proof Δ (endpoints s (fst x) (snd x))) : Proof Δ (Entries.valid test s x) := by
  rw [← inst] at h
  exact (Test.correct _ free).give h

def slotMem (e : Proof Δ (Travel.slot g i x)) : Proof Δ (mem g x) :=
  Inputs.included (.conjLeft (diagonalLaw.prove diagonalRules g .zero .zero)) e

def build (h : ∀ {A : Formula n} {i j : Term n}, Proof (A :: Δ) (mem g (pair i j)) →
    Proof (A :: Δ) (endpoints s i j)) : Proof Δ (valid s g) := by
  refine Entries.build (.impIntro (give (h ?_)))
  exact (mapTwo Lists.member (.refl _) (PairRange.allPairs _)).eqTrans (slotMem (Inputs.available assumeEq))

def change (e : Proof Δ (.eq g h)) (p : Proof Δ (valid s h)) : Proof Δ (valid s g) :=
  (mapTwo (Inputs.check (Entries.step test)) (mapOne Lists.size e)
    (mapTwo .pairCode e (.refl _))).eqTrans p

def agree (h : Proof Δ (valid s (graph s))) (e : Proof Δ (agrees s i j)) :
    Proof Δ (related s i s j) :=
  .conjRight (.conjRight (pairRead h (.conjLeft (.conjRight (.conjRight e)))))

end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
