import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydBoard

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

namespace Symmetry

def test : Program 2 :=
  Lists.member.apply₂ (.proj 1) (pairCode.apply₂ (rightCode.apply₁ (.proj 0)) (leftCode.apply₁ (.proj 0)))

def symmetric (g : Term n) := Entries.allAt test g g

def equation (g i j : Term n) :
    Proof Δ (.eq (.binary test (pair i j) g) (.binary Lists.member g (pair j i))) := by
  let ys := Path.binaryArgs (pair i j) g
  have a : Proof Δ (.eq (.app (.proj 0) ys) (pair i j)) := .equation (.proj 0 ys)
  exact binaryComp Lists.member _ _ ys (.equation (.proj 1 ys))
    (binaryComp .pairCode _ _ ys (Path.Copy.R a) (Path.Copy.L a))

def read (h : Proof Δ (symmetric g)) (hit : Proof Δ (link g i j)) :
    Proof Δ (link g j i) :=
  (equation _ _ _).symmEq.eqTrans (Entries.get h (Reindex.search hit))

def build (h : ∀ {A : Formula n} {i j : Term n}, Proof (A :: Δ) (link g i j) →
    Proof (A :: Δ) (link g j i)) : Proof Δ (symmetric g) := by
  refine Entries.build (.impIntro ?_)
  let idx := Inputs.witness (Entries.step test) (size g) (pair g g)
  let x := Env.get g idx
  have pairEq := PairRange.allPairs (Δ := Inputs.inRange g idx :: Δ) x
  exact (mapTwo test pairEq.symmEq (.refl _)).eqTrans ((equation _ _ _).eqTrans
    (h ((mapTwo Lists.member (.refl _) pairEq).eqTrans (Color.slotMem (Inputs.available assumeEq)))))

def change (e : Proof Δ (.eq g h)) (ok : Proof Δ (symmetric h)) :
    Proof Δ (symmetric g) := Minimum.Build.moveEntries e e ok

def glue (hit : Proof Δ (Grid.passes Grid.glue (pair i j) g)) :
    Proof Δ (Grid.passes Grid.glue (pair j i) g) := by
  let ys := Path.binaryArgs (pair i j) g
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair i j)) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) g) := .equation (.proj 1 ys)
  have l := Path.Copy.L p
  have r := Path.Copy.R p
  have fwd := binaryComp Lists.member _ _ ys q (binaryComp .pairCode _ _ ys l r)
  have rev := binaryComp Lists.member _ _ ys q (binaryComp .pairCode _ _ ys r l)
  refine Orient.split (.eq i j) ?_ ?_
  · exact (mapTwo Grid.glue (mapTwo .pairCode (Proof.refl j) assumeEq) (.refl _)).eqTrans (Grid.diagonal _ _)
  let P := (Formula.eq i j).neg
  have ne : Proof (P :: Δ) P := .logical (.premise .zero)
  refine Orient.split (mem g (pair i j)) ?_ ?_
  · exact Agreement.reverse assumeEq
  · let Q := (mem g (pair i j)).neg
    have no : Proof (Q :: P :: Δ) Q := .logical (.premise .zero)
    have denied : Proof (Q :: P :: Δ) (Formula.eq
        (.app (orP (equalP (leftCode.apply₁ (.proj 0)) (rightCode.apply₁ (.proj 0)))
          (Grid.rel (.proj 1) (leftCode.apply₁ (.proj 0)) (rightCode.apply₁ (.proj 0)))) ys) .one).neg := by
      have diff := Orient.equalNo (PRA.under P l) (PRA.under P r) ne
      refine .impIntro (.impElim (PRA.under _ no) ?_)
      exact (PRA.under _ (PRA.under Q (PRA.under P fwd.symmEq))).eqTrans
        (Color.rightOr assumeEq (PRA.under _ (PRA.under Q diff)))
    have backward := (PRA.under Q (PRA.under P rev.symmEq)).eqTrans
      (Color.rightOr (PRA.under Q (PRA.under P hit)) denied)
    exact Agreement.direct backward


def initial (d g : Term n) : Proof Δ (symmetric (Grid.address Grid.glue d g)) := by
  refine build ?_
  intro A i j hit
  have info := Color.ungrid hit
  exact Grid.edge (.conjLeft (.conjRight info)) (.conjLeft info) (glue (.conjRight (.conjRight info)))

end Symmetry

end Floyd

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
