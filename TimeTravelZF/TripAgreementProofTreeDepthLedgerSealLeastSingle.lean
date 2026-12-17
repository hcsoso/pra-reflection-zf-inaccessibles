import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealLeastDescent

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

namespace Minimum.Reply
open Seal Build
variable {tape arg out : Term n}

def singleActive (A : F) (d w z : Term n)
    (active : Proof Δ (Full.active labels tape N p s log stack trees ctx xs cs))
    (h : Proof Δ (checked labels N p s log w (neg (goal A)) d (rewritten (goal A) d w z))) :
    Proof Δ (Full.active labels tape N p s log stack trees (single (neg (goal A))) (single d)
      (single (rewritten (goal A) d w z))) := by
  have left := Proof.conjLeft active
  have ready := Proof.conjLeft left
  have phys := Proof.conjLeft (Proof.conjRight ready)
  have trace := Proof.conjLeft (Proof.conjRight left)
  have geo := Proof.conjRight (Proof.conjRight active)
  refine .conjIntro (.conjIntro (.conjIntro (singleChecks (.conjLeft ready) h)
    (.conjIntro ?_ (.conjRight (.conjRight ready)))) (.conjIntro ?_ (.conjRight (.conjRight left)))) ?_
  · exact .conjIntro (Physical.State.board phys) (.conjIntro (Physical.State.saved phys)
      (Physical.add (Physical.empty _) (Physical.leaf (by decide)
        (Physical.other (by decide) (by decide) (by decide)))))
  · exact .conjIntro (Seal.State.sync trace) (.conjIntro (Seal.State.saved trace)
      (Seal.Tree.add (Seal.Tree.empty _ _ _ _) (Seal.Tree.leaf (by decide) (inactive (j := 1) (by decide)))))
  · refine .conjIntro (.conjLeft (.conjRight active)) ?_
    exact .conjIntro (Geometry.State.saved geo) (Geometry.add (Geometry.empty _ _)
      (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide))))

end Minimum.Reply
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
