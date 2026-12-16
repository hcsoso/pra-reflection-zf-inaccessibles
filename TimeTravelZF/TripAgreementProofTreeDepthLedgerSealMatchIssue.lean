import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealMatchRead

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

namespace Seal.Match
open Support.Check.Origin (insMatrix label)

variable {tape bound e ps : Term n}

def edgeAt (N g : Term n) (edge : Proof Δ (boundedEdge s i j)) :
    let u := Exit.page N s g
    Proof Δ (.conj (validAt (width u) i) (mem (pastDown u) (pair i j))) := by
  let x := Anchor.index s g
  let h : Term n := lengthTwo .zero
  have first := transferEdge (prepareDots (Δ := Δ) N s x h) (prepareDown N s x h) edge
  have ins := growIns.edges h (beginIns N s x h) first
  have here := growLoop.edges .zero (loopZero N (mid N s x h)) ins
  have saved := bornEdge N .zero here
  exact .conjIntro (.conjLeft saved) (.conjRight (.conjRight saved))

def issue (g x b : Term n) (old : Proof Δ (valid labels tape N))
    (key : Proof Δ (Travel.slot (dots s) j (Support.point N j k .zero)))
    (hit : Proof Δ (Travel.slot labels k (label c ps)))
    (edge : Proof Δ (boundedEdge s i j)) (early : Proof Δ (Env.live j ps))
    (formula : Proof Δ (.eq f (insMatrix c)))
    (obj : Proof Δ (.eq (Env.obj w) (push i (push j ps)))) (nums : Proof Δ (.eq (Env.nums w) .zero)) :
    Proof Δ (valid (Support.Check.Origin.next labels (.numeral 2))
      (Records.newTape tape N s g i j w f x b) N) := by
  have prior := move (blankDraw labels (.numeral 2)) old
  have both := edgeAt N g edge
  have frozen := Support.onMarked N (Anchor.index s g) key
  have data := write frozen (Support.Check.Origin.nextKeep (.numeral 2) hit)
    (Proof.conjLeft both) (Proof.conjRight both) early formula obj nums
  exact Entries.append
    (Records.padAll .one (emptyRow _ _) (Records.padAll (.numeral 2) (emptyRow _ _) prior))
    (encode (store data))

end Seal.Match
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
