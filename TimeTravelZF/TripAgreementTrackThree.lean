import TimeTravelZF.TripAgreementTrackResume

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Inputs.Archive.Links.Cert.Vault.Special.Support (clock)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check (header)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin
open Funding (required)
variable {log book vault shelf labels key : Term n}

open Exit Reindex Lowering Placement Funding Annotation
namespace Batch
variable {ctx xs ann refs ms tag : Term n}

open PairRange (antisymm strictBound)

def via (L : Proof Δ (validAt d i)) (R : Proof Δ (validAt d j))
    (a : Proof Δ (mem (Grid.stages d g k) (pair i k)))
    (b : Proof Δ (mem (Grid.stages d g k) (pair k j)))
    (bound : Proof Δ (Internal.lower m (.unary .succ k))) :
    Proof Δ (mem (Grid.stages d g m) (pair i j)) := by
  have next : Proof Δ (Grid.invariant d g i j (.unary .succ k)) :=
    .conjIntro L (.conjIntro R (changeMem (Grid.advance _ _ _) (Grid.edge L R (connect a b))))
  have done := continueAt next (.binary .sub m (.unary .succ k))
  exact changeMem (mapTwo (.recNat Grid.base Grid.step) bound.symmEq (.refl _))
    (.conjRight (.conjRight done))

def three (L : Proof Δ (validAt d i)) (A : Proof Δ (validAt d a))
    (B : Proof Δ (validAt d b)) (R : Proof Δ (validAt d j))
    (e : Proof Δ (mem g (pair i a))) (f : Proof Δ (mem g (pair a b)))
    (h : Proof Δ (mem g (pair b j))) :
    Proof Δ (mem (.binary Diagram.closeEdges d g) (pair i j)) := by
  let P := Internal.lower a b
  let Q := Internal.lower b a
  refine casesOf (P := P) (Q := upper a b) (Internal.compare a b) ?_ ?_
  · refine casesOf (P := Q) (Q := upper b a) (Internal.compare b a) ?_ ?_
    · have eq := antisymm (PRA.under Q (show Proof (P :: Δ) P from assumeEq)) assumeEq
      have last := changeMem (Proof.refl (Δ := Q :: P :: Δ) g) (PRA.under Q (PRA.under P h))
      have edge := (mapTwo Lists.member (Proof.refl g) (mapTwo .pairCode eq (.refl j))).eqTrans last
      exact closePath (PRA.under Q (PRA.under P L)) (PRA.under Q (PRA.under P A))
        (PRA.under Q (PRA.under P R)) (PRA.under Q (PRA.under P e)) edge
    · have mid := via (PRA.under (upper b a) (PRA.under P A)) (PRA.under _ (PRA.under P R))
        (PRA.under _ (PRA.under P (through A B f b))) (PRA.under _ (PRA.under P (through B R h b))) (m := a) (strictBound assumeEq)
      exact changeMem (closeEq _ _) (via (PRA.under _ (PRA.under P L)) (PRA.under _ (PRA.under P R))
        (PRA.under _ (PRA.under P (through L A e a))) mid (PRA.under _ (PRA.under P A)))
  · have mid := via (PRA.under (upper a b) L) (PRA.under _ B)
      (PRA.under _ (through L A e a)) (PRA.under _ (through A B f a)) (m := b) (strictBound assumeEq)
    exact changeMem (closeEq _ _) (via (PRA.under _ L) (PRA.under _ R) mid
      (PRA.under _ (through B R h b)) (PRA.under _ B))

def satThree (down : Term n) (L : Proof Δ (validAt d i)) (A : Proof Δ (validAt d a))
    (B : Proof Δ (validAt d b)) (R : Proof Δ (validAt d j))
    (e : Proof Δ (Grid.passes glue (pair i a) g)) (f : Proof Δ (Grid.passes glue (pair a b) g))
    (h : Proof Δ (Grid.passes glue (pair b j) g)) :
    Proof Δ (mem (fst (sat d g down)) (pair i j)) :=
  changeMem (satEq _ _ _) (three L A B R (Grid.edge L A e) (Grid.edge A B f) (Grid.edge B R h))
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
