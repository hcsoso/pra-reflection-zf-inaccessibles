import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydPhysical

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

namespace Seed
def loops : Term n := push (pair .zero .zero) (push (pair .one .one) .zero)
def down : Term n := push (pair .zero .one) .zero

def diagonal (e : Proof Δ (.eq (pair x x) (pair a b))) : Proof Δ (.eq a b) :=
  (Annotation.head e).symmEq.eqTrans ((pairFields.left _ _).eqTrans
    ((pairFields.right _ _).symmEq.eqTrans (Annotation.tail e)))

def equal (h : Proof Δ (link loops a b)) : Proof Δ (.eq a b) :=
  Grid.splitMem h (.impIntro (diagonal assumeEq)) (.impIntro
    (Grid.splitMem (x := pair .one .one) (g := .zero) (a := pair a b) assumeEq
      (.impIntro (diagonal assumeEq)) (.impIntro (.absurd (.impElim (nilFalse _) assumeEq)))))

def unique (h : Proof Δ (link down a b)) : Proof Δ (.eq (pair .zero .one) (pair a b)) :=
  Grid.splitMem h (.impIntro assumeEq) (.impIntro (.absurd (.impElim (nilFalse _) assumeEq)))

def changeEnds (l : Proof Δ (.eq a i)) (r : Proof Δ (.eq b j))
    (h : Proof Δ (link g i j)) : Proof Δ (link g a b) :=
  (mapTwo Lists.member (.refl _) (mapTwo .pairCode l r)).eqTrans h

def sameClosed (d : Term n) : Proof Δ (closed d loops) := by
  refine Floyd.build ?_
  intro P Q R a b c _ _ _
  let Γ := link loops b c :: link loops a b :: validAt d b :: R :: Q :: P :: Δ
  have l : Proof Γ (link loops a b) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (.impIntro (changeEnds (equal l) (.refl _) assumeEq)))

def downClosed (d : Term n) : Proof Δ (closed d down) := by
  refine Floyd.build ?_
  intro P Q R a b c _ _ _
  let Γ := link down b c :: link down a b :: validAt d b :: R :: Q :: P :: Δ
  have l : Proof Γ (link down a b) := .logical (.premise (.succ .zero))
  have r : Proof Γ (link down b c) := assumeEq
  have left := (pairFields.right _ _).symmEq.eqTrans (Annotation.tail (unique l))
  have right := (pairFields.left _ _).symmEq.eqTrans (Annotation.head (unique r))
  exact .impIntro (.impIntro (.impIntro (.absurd
    (.impElim (.succNotZero .zero) (left.eqTrans right.symmEq)))))

def symmetry : Proof Δ (Symmetry.symmetric loops) := by
  refine Symmetry.build ?_
  intro P a b h
  exact changeEnds (equal h).symmEq (equal h) h

def action (d : Term n) : Proof Δ (Action.valid d loops down) := by
  refine Action.build ?_
  intro P Q R a b c _ _ _
  have eq := equal (branchAssumption (Δ := R :: Q :: P :: Δ) (link loops a b))
  exact .impIntro (.conjIntro (.impIntro (changeEnds (PRA.under _ eq) (.refl _) assumeEq))
    (.impIntro (changeEnds (.refl _) (PRA.under _ eq.symmEq) assumeEq)))

def physicalSeed (N : Term n) : Proof Δ (physical (Anchor.initial N)) := by
  have data := Annotation.head (Anchor.seedRest (Δ := Δ) N)
  have e := Annotation.head data
  have f := Annotation.tail data
  exact .conjIntro (.conjIntro (transport (.refl _) e (sameClosed _)) (transport (.refl _) f (downClosed _)))
    (.conjIntro (Symmetry.change e symmetry) (actAt (.refl _) e f (action _)))

end Seed

end Floyd

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
