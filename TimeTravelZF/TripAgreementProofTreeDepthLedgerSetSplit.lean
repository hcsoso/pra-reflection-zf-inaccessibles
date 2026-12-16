import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetDispatch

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

namespace SetLog
open Support (clock)
open Support.Check (which)
open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open TriggerDraw

open Support.Check.Origin (Side Answer)
open Support.Check.Scope (bodyOf argsOf)

def tag (t : Term n) (m : Nat) := Formula.eq (which (Annotation.frame t)) (.numeral m)

/-- The handler sees the source and page of the selected occurrence.
An unrelated entry with the same formula cannot supply this evidence. -/
def Read.classify (D : Read Δ N s labels f t r)
    (left : Side (tag t 3 :: Δ) N s labels f t r (leftHole (bodyOf (Annotation.frame t))) →
      Proof (tag t 3 :: Δ) R)
    (right : Side (tag t 4 :: Δ) N s labels f t r (rightHole (bodyOf (Annotation.frame t))) →
      Proof (tag t 4 :: Δ) R)
    (collect : let w := Annotation.frame t
               let arg := bodyOf w
               Answer (tag t 5 :: Δ) N s f t r (colHole (fst arg) (snd arg)) (snd arg) .one →
               Proof (tag t 5 :: Δ) (Travel.slot (argsOf w) (fst arg) (Support.Check.chosen w)) →
               Proof (tag t 5 :: Δ) R) : Proof Δ R := by
  have A : Proof Δ (.imp (tag t 3) R) := .impIntro (left ((D.under _).left assumeEq))
  have B : Proof Δ (.imp (tag t 4) R) := .impIntro (right ((D.under _).right assumeEq))
  have C : Proof Δ (.imp (tag t 5) R) := by
    have data := (D.under (tag t 5)).collection assumeEq
    exact .impIntro (collect data.1 data.2)
  have kinds := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight D.shape)))
  refine Orient.split (tag t 3) (.impElim (PRA.under _ A) assumeEq) ?_
  have tail := Proof.impElim (PRA.under (tag t 3).neg kinds) (branchAssumption _)
  exact Orient.split (tag t 4)
    (.impElim (PRA.under _ (PRA.under _ B)) assumeEq)
    (.impElim (PRA.under _ (PRA.under _ C)) (.impElim (PRA.under _ tail) (branchAssumption _)))

def splitReturn {arg out : Term n}
    (old : SpecialReturn Δ driver (withSets gate) p i g s log stack trees t r arg out)
    (h : Proof Δ (atReturn labels ((source driver).budget p) p s log stack trees t r arg out))
    (minimum : ∀ A ∈ Minimum.Gate.catalog,
      Proof Δ (.imp (Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r)) R))
    (sets : let P := applies (Links.target t r)
            Read (P :: Δ) ((source driver).budget p) s labels (sourceF r) t r → Proof (P :: Δ) R)
    (other : Proof Δ (.imp (.eq (.unary gate (Links.target t r)) .one) R)) :
    Proof Δ R := by
  refine splitMinimum old minimum (.impIntro ?_)
  let yes := Formula.eq (.unary (choose gate) (Links.target t r)) .one
  let P := applies (Links.target t r)
  have done : Proof Δ (.imp P R) :=
    .impIntro (sets (fetch (PRA.under P (.conjLeft (.conjRight h))) (PRA.under P (.conjLeft h))
      (PRA.under P old.zero) assumeEq))
  exact split (gate := gate) (branchAssumption (Δ := Δ) yes) (PRA.under _ done) (PRA.under _ other)

end SetLog
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
