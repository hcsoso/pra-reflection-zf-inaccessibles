import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydWitness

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

def endpoints (hit : Proof Δ (link (eqPart d g) i j)) :
    Proof Δ (.conj (validAt d i) (validAt d j)) := by
  let es := Grid.address Grid.glue d g
  have start := changeMem (Grid.closeEq d es).symmEq hit
  refine casesOf (zeroCases d) ?_ ?_
  · have e := (mapTwo (.recNat Grid.base Grid.step) (assumeEq :
      Proof (.eq d .zero :: Δ) (.eq d .zero)) (Proof.refl (pair d es))).eqTrans (Grid.start d es)
    have info := Color.ungrid (changeMem e.symmEq (PRA.under _ start))
    exact .conjIntro (.conjLeft info) (.conjLeft (.conjRight info))
  · have e := (mapTwo (.recNat Grid.base Grid.step) (assumeEq :
      Proof (.eq d (.unary .succ (.unary .pred d)) :: Δ) (.eq d (.unary .succ (.unary .pred d))))
      (Proof.refl (pair d es))).eqTrans (Grid.advance d es _)
    have info := Color.ungrid (changeMem e.symmEq (PRA.under _ start))
    exact .conjIntro (.conjLeft info) (.conjLeft (.conjRight info))

def src (h i j g : Term n) := Search.pick Grid.witness h (pair (pair i j) g)
def arrows (d g h : Term n) := Grid.address Grid.arrows d (pair g h)

def witness (hit : Proof Δ (link (arrows d g h) i j)) :
    let x := src h i j g
    Proof Δ (.conj (link h (fst x) (snd x)) (.conj (link g i (fst x)) (link g (snd x) j))) := by
  have ok := Proof.conjRight (Proof.conjRight (Color.ungrid hit))
  let ys := Path.binaryArgs (pair i j) (pair g h)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair i j)) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) (pair g h)) := .equation (.proj 1 ys)
  have e := binaryComp (Lists.existsIn Grid.witness) _ _ ys (Path.Copy.R q)
    (binaryComp .pairCode _ _ ys p (Path.Copy.L q))
  have found := Search.extract (e.symmEq.eqTrans ok)
  let x := src h i j g
  let vs := Path.binaryArgs x (pair (pair i j) g)
  have a : Proof Δ (.eq (.app (.proj 0) vs) x) := .equation (.proj 0 vs)
  have b : Proof Δ (.eq (.app (.proj 1) vs) (pair (pair i j) g)) := .equation (.proj 1 vs)
  have eq := Path.Copy.R b
  have ij := Path.Copy.L b
  have left := binaryComp Lists.member _ _ vs eq (binaryComp .pairCode _ _ vs
    (Path.Copy.L ij) (unaryComp .leftCode _ vs a))
  have right := binaryComp Lists.member _ _ vs eq (binaryComp .pairCode _ _ vs
    (unaryComp .rightCode _ vs a) (Path.Copy.R ij))
  have parts := Color.both (Proof.conjRight found)
  exact .conjIntro ((mapTwo Lists.member (.refl _) (PairRange.allPairs x)).eqTrans (.conjLeft found))
    (.conjIntro (left.symmEq.eqTrans (.conjLeft parts)) (right.symmEq.eqTrans (.conjRight parts)))

def reattach (l : Proof Δ (validAt d a)) (r : Proof Δ (validAt d b))
    (left : Proof Δ (link (eqPart d g) a i)) (right : Proof Δ (link (eqPart d g) j b))
    (hit : Proof Δ (link (arrows d (eqPart d g) h) i j)) :
    Proof Δ (link (arrows d (eqPart d g) h) a b) := by
  have w := witness hit
  have x := Proof.conjLeft (Proof.conjRight w)
  have y := Proof.conjRight (Proof.conjRight w)
  have lx := endpoints x
  have ry := endpoints y
  exact Grid.edge l r (Grid.arrowPass
    (transitive l (.conjLeft lx) (.conjRight lx) left x)
    (transitive (.conjLeft ry) (.conjRight ry) r y right) (.conjLeft w))

end Floyd

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
