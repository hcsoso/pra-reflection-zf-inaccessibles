import TimeTravelZF.TripAgreementProofTreeDepthColorMap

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

def shorterBounds (g t : Term n) :
    Proof Δ (.conj (Internal.lower (size g) (shorter g t)) (Internal.lower (size t) (shorter g t))) := by
  let z := Term.binary .sub (size t) (size g)
  refine casesOf (P := .eq z .zero) (Q := .eq z (.unary .succ (.unary .pred z))) (zeroCases z) ?_ ?_
  · have e : Proof (.eq z .zero :: Δ) (.eq z .zero) := assumeEq
    have eq := (mapThree .ifZero e (.refl (size t)) (.refl (size g))).eqTrans (zeroBranch _ _)
    exact .conjIntro (replaceBound (.refl _) eq.symmEq (withinFromSub e))
      (replaceBound (.refl _) eq.symmEq (withinSelf _))
  · let P := Formula.eq z (.unary .succ (.unary .pred z))
    have e : Proof (P :: Δ) P := assumeEq
    have nz : Proof (P :: Δ) (nonzeroTerm z) :=
      .impIntro (.impElim (.succNotZero _) ((PRA.under _ e.symmEq).eqTrans assumeEq))
    have eq := (mapThree .ifZero e (.refl (size t)) (.refl (size g))).eqTrans (succBranch _ _ _)
    exact .conjIntro (replaceBound (.refl _) eq.symmEq (withinSelf _))
      (replaceBound (.refl _) eq.symmEq (withinPrev (bigger nz)))

def unzip (hit : Proof Δ (mem (.binary Lists.zipEdges g t) x)) :
    let i := Exit.pos (mapped cell (indices (shorter g t)) (pair g t)) x
    Proof Δ (.conj (inRange g i) (.conj (inRange t i)
      (.eq x (pair (Env.get g i) (Env.get t i))))) := by
  have eq := zipEq (Δ := Δ) g t
  have src := unmap cell _ _ (changeMem eq.symmEq hit)
  have lt := replaceBound (rangeSize _) (.refl _) (Proof.conjLeft src)
  have same := Inputs.value (rangeSlot lt)
  have bounds := shorterBounds (Δ := Δ) g t
  have a := extendBound (Proof.conjLeft bounds) lt
  have b := extendBound (Proof.conjRight bounds) lt
  exact .conjIntro a (.conjIntro b ((Proof.conjRight src).eqTrans
    ((mapTwo cell same (.refl _)).eqTrans (cellEq (Inputs.available a) (Inputs.available b)))))

def zip (g t : Term n) (h : ∀ {P : Formula n} {i : Term n},
    Proof (P :: Δ) (inRange g i) → Proof (P :: Δ) (inRange t i) →
    Proof (P :: Δ) (endpoints s (Env.get g i) (Env.get t i))) :
    Proof Δ (valid s (.binary Lists.zipEdges g t)) := by
  refine build ?_
  intro P i j hit
  have src := unzip hit
  exact project (.conjRight (.conjRight src)) (h (.conjLeft src) (.conjLeft (.conjRight src)))

end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
