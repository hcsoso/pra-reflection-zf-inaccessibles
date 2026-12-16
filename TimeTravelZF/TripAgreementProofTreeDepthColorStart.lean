import TimeTravelZF.TripAgreementProofTreeDepthColorSeedDots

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

namespace Boards

def emptyPage (N : Term n) : Proof Δ (board (view (Anchor.initial N) (firstPage N))) := by
  let s := Anchor.initial N
  let u := firstPage N
  have ds : Proof Δ (.eq (dots (view s u)) .zero) :=
    (Archive.points _ _).eqTrans (pairFields.left _ _)
  have gs : Proof Δ (.eq (graph (view s u)) .zero) :=
    (Archive.graphEq _ _).eqTrans ((mapOne .leftCode
      ((mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _))).eqTrans
      (pairFields.left _ _))
  exact .conjIntro (castEntries gs (Entries.nil _ _)) (castEntries ds (Entries.nil _ _))

def onePage (N : Term n) : Proof Δ (board (view (Anchor.initial N) (secondPage N))) := by
  let s := Anchor.initial N
  let u := secondPage N
  have ds : Proof Δ (.eq (dots (view s u)) (push (leftDot N) .zero)) :=
    (Archive.points _ _).eqTrans (pairFields.left _ _)
  have gs : Proof Δ (.eq (graph (view s u)) (push (pair .zero .zero) .zero)) :=
    (Archive.graphEq _ _).eqTrans ((mapOne .leftCode
      ((mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _))).eqTrans
      (pairFields.left _ _))
  exact .conjIntro (castEntries gs (single (self (first ds))))
    (castEntries ds (single (Picture.emit (left N (pairFields.left _ _)))))

def start (N : Term n) : Proof Δ (valid (Anchor.initial N)) := by
  have ds := (mapOne .leftCode (seedBoard (Δ := Δ) N)).eqTrans (pairFields.left _ _)
  have gs := (mapOne .leftCode ((mapOne .leftCode (seedRest (Δ := Δ) N)).eqTrans
    (pairFields.left _ _))).eqTrans (pairFields.left _ _)
  have a := first ds
  have b := second ds
  exact .conjIntro (.conjIntro (castEntries gs (double (self a) (self b)))
    (castEntries ds (double (Picture.emit (left N (.refl _))) (Picture.emit (right N a)))))
    (castEntries (pagesEq N) (double (give (emptyPage N)) (give (onePage N))))

end Boards
end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
