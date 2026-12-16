import TimeTravelZF.TripAgreementProofTreeDepthColorDraw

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

def unmap (f : Program 2) (g p : Term n) (hit : Proof Δ (mem (mapped f g p) x)) :
    let i := Exit.pos (mapped f g p) x
    Proof Δ (.conj (Inputs.inRange g i) (.eq x (.binary f (Env.get g i) p))) := by
  have out := Reindex.search hit
  have len := Proof.conjRight ((sizeLaw f).prove (Δ := Δ) (sizeRules _) g .zero p)
  have lt := replaceBound len (.refl _) (Grid.inside out)
  have input := Inputs.available lt
  exact .conjIntro lt ((Inputs.value out).symmEq.eqTrans (Inputs.value (mappedSlot f p input)))

def shiftEq (x m : Term n) :
    Proof Δ (.eq (.binary shiftPair x m) (pair (plus m (fst x)) (plus m (snd x)))) := by
  let ys := Path.binaryArgs x m
  have p : Proof Δ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) m) := .equation (.proj 1 ys)
  exact binaryComp .pairCode _ _ ys (binaryComp .add _ _ ys q (unaryComp .leftCode _ ys p))
    (binaryComp .add _ _ ys q (unaryComp .rightCode _ ys p))

def project (e : Proof Δ (.eq (pair i j) (pair x y))) (h : Proof Δ (endpoints s x y)) :
    Proof Δ (endpoints s i j) :=
  cast ((pairFields.left _ _).symmEq.eqTrans ((mapOne .leftCode e.symmEq).eqTrans (pairFields.left _ _)))
    ((pairFields.right _ _).symmEq.eqTrans ((mapOne .rightCode e.symmEq).eqTrans (pairFields.right _ _))) h

def carry (a d u v j z : Term n) (h : Proof Δ (coherent s)) :
    Proof Δ (valid (result s a d u v j z) (.binary shiftedEdges (graph s) (width u))) := by
  refine build ?_
  intro P i k hit
  have src := unmap shiftPair (graph s) (width u) hit
  have e := read (PRA.under P h) (slotMem (Inputs.available (.conjLeft src)))
  have l := Proof.conjLeft e
  have r := Proof.conjLeft (Proof.conjRight e)
  have len := (countTrip (Δ := P :: Δ) s a d u v j z).symmEq
  exact project ((Proof.conjRight src).eqTrans (shiftEq _ _))
    (.conjIntro (replaceBound len (.refl _) (Grid.offset _ l))
      (.conjIntro (replaceBound len (.refl _) (Grid.offset _ r))
        (Ledger.transitive (Ledger.reverse (Ledger.trip _ _ _ _ _ _ l))
          (Ledger.transitive (.conjRight (.conjRight e)) (Ledger.trip _ _ _ _ _ _ r)))))

end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
