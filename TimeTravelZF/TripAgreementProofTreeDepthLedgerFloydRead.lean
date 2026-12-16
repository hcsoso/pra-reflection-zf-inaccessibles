import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydTest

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

namespace Floyd

def read (ok : Proof Δ (valid d g k)) (l : Proof Δ (validAt d a))
    (m : Proof Δ (validAt d b)) (r : Proof Δ (validAt d c)) : Proof Δ (rule g k a b c) := by
  have left := (nestAt _ _ _ _).elim (Inputs.read ok l)
  have mid := (nestAt _ _ _ _).elim (Inputs.read left m)
  rw [← subst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _).symmEq.eqTrans (Inputs.read mid r))

def give (d : Term n) (h : Proof Δ (rule g k a b c)) :
    Proof Δ (Inputs.ok test c (pair d (pair b (pair a (pair g k))))) := by
  rw [← subst] at h
  exact (equation _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

def build (h : ∀ {P Q R : Formula n} {a b c : Term n},
    Proof (R :: Q :: P :: Δ) (validAt d a) → Proof (R :: Q :: P :: Δ) (validAt d b) →
    Proof (R :: Q :: P :: Δ) (validAt d c) → Proof (R :: Q :: P :: Δ) (rule g k a b c)) :
    Proof Δ (valid d g k) := by
  refine Inputs.certify (.impIntro ((nestAt _ _ _ _).intro ?_))
  refine Inputs.certify (.impIntro ((nestAt _ _ _ _).intro ?_))
  refine Inputs.certify (.impIntro (give d ?_))
  exact h (PRA.under _ (PRA.under _ assumeEq)) (PRA.under _ assumeEq) assumeEq

def compose (ok : Proof Δ (valid d g k)) (l : Proof Δ (validAt d a))
    (m : Proof Δ (validAt d b)) (r : Proof Δ (validAt d c))
    (early : Proof Δ (validAt k b)) (left : Proof Δ (link g a b)) (right : Proof Δ (link g b c)) :
    Proof Δ (link g a c) :=
  .impElim (.impElim (.impElim (read ok l m r) early) left) right

def base (d g : Term n) : Proof Δ (valid d g .zero) := by
  refine build ?_
  intro P Q R a b c _ _ _
  exact .impIntro (.absurd (.impElim (.succNotZero _) (withinZero assumeEq)))

def via (g k i j : Term n) :=
  Formula.imp (link g i j).neg (.conj (link g i k) (link g k j))

def expand (h : Proof Δ (link (Grid.stages d g (.unary .succ k)) i j)) :
    Proof Δ (via (Grid.stages d g k) k i j) := by
  let es := Grid.stages d g k
  have hit := Proof.conjRight (Proof.conjRight (Color.ungrid
    (changeMem (Grid.advance d g k).symmEq h)))
  let ys := Path.binaryArgs (pair i j) (pair k es)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair i j)) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) (pair k es)) := .equation (.proj 1 ys)
  have l := Path.Copy.L p
  have r := Path.Copy.R p
  have data := Path.Copy.R q
  have mid := Path.Copy.L q
  have first := binaryComp Lists.member _ _ ys data (binaryComp .pairCode _ _ ys l r)
  let P := (link es i j).neg
  have no := branchAssumption (Δ := Δ) P
  have sides := Color.both (Color.rightOr (PRA.under P hit) (.impIntro (.impElim (PRA.under _ no)
    ((PRA.under _ (PRA.under P first.symmEq)).eqTrans assumeEq))))
  exact .impIntro (.conjIntro ((PRA.under P
    (binaryComp Lists.member _ _ ys data (binaryComp .pairCode _ _ ys l mid)).symmEq).eqTrans
      (Proof.conjLeft sides)) ((PRA.under P
    (binaryComp Lists.member _ _ ys data (binaryComp .pairCode _ _ ys mid r)).symmEq).eqTrans
      (Proof.conjRight sides)))

end Floyd

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
