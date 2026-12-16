import TimeTravelZF.TripAgreementProofTreeDepthColorBridge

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

def glue (old : Proof Δ (valid s g)) (hit : Proof Δ (Grid.passes Grid.glue (pair i j) g)) :
    Proof Δ (related s i s j) := by
  let ys := Path.binaryArgs (pair i j) g
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair i j)) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) g) := .equation (.proj 1 ys)
  have l := Path.Copy.L p
  have r := Path.Copy.R p
  have fwd := binaryComp Lists.member _ _ ys q (binaryComp .pairCode _ _ ys l r)
  have rev := binaryComp Lists.member _ _ ys q (binaryComp .pairCode _ _ ys r l)
  refine Orient.split (.eq i j) (Ledger.reflex _ assumeEq) ?_
  let P := (Formula.eq i j).neg
  have ne : Proof (P :: Δ) P := .logical (.premise .zero)
  refine Orient.split (mem g (pair i j)) ?_ ?_
  · exact .conjRight (.conjRight (pairRead (PRA.under _ (PRA.under P old)) assumeEq))
  · let Q := (mem g (pair i j)).neg
    have no : Proof (Q :: P :: Δ) Q := .logical (.premise .zero)
    have denied : Proof (Q :: P :: Δ) (Formula.eq
        (.app (orP (equalP (leftCode.apply₁ (.proj 0)) (rightCode.apply₁ (.proj 0)))
          (Grid.rel (.proj 1) (leftCode.apply₁ (.proj 0)) (rightCode.apply₁ (.proj 0)))) ys) .one).neg := by
      have diff := Orient.equalNo (PRA.under P l) (PRA.under P r) ne
      refine .impIntro (.impElim (PRA.under _ no) ?_)
      exact (PRA.under _ (PRA.under Q (PRA.under P fwd.symmEq))).eqTrans
        (rightOr assumeEq (PRA.under _ (PRA.under Q diff)))
    have backward := (PRA.under Q (PRA.under P rev.symmEq)).eqTrans
      (rightOr (PRA.under Q (PRA.under P hit)) denied)
    exact Ledger.reverse (.conjRight (.conjRight (pairRead (PRA.under Q (PRA.under P old)) backward)))

def initial (old : Proof Δ (valid s g)) :
    Proof Δ (valid s (Grid.address Grid.glue (count s) g)) := by
  refine build ?_
  intro A i j hit
  have info := ungrid hit
  exact .conjIntro (.conjLeft info) (.conjIntro (.conjLeft (.conjRight info))
    (glue (PRA.under A old) (.conjRight (.conjRight info))))

def advance (k : Term n) (old : Proof Δ (valid s g)) :
    Proof Δ (valid s (Grid.address Grid.bridge d (pair k g))) := by
  refine build ?_
  intro A i j hit
  exact bridge (PRA.under A old) (.conjRight (.conjRight (ungrid hit)))

end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
