import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealLeastLeaves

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

namespace Minimum.Build
open Seal
variable {tape : Term n}

def drawingArchive (labels tape s log trees : Term n) :=
  Formula.conj (PhysicalSaved.valid s log trees)
    (.conj (ArchiveCheck.valid labels tape (size tape) s log trees)
      (GeometryArchive.valid labels s log trees))

def castDrawing {more : Term n} (L : Proof Δ (.eq labels next)) (T : Proof Δ (.eq tape more))
    (E : Proof Δ (.eq log l)) (B : Proof Δ (.eq trees u))
    (old : Proof Δ (drawingArchive next more s l u)) :
    Proof Δ (drawingArchive labels tape s log trees) := by
  have phys := Proof.conjLeft old
  have rest := Proof.conjRight old
  have len := (mapOne Lists.size E).eqTrans ((Proof.conjLeft phys).eqTrans (mapOne Lists.size B.symmEq))
  have cfg := mapTwo .pairCode (Proof.refl s) B
  have top := mapTwo .pairCode L (mapTwo .pairCode T (mapOne Lists.size T))
  exact .conjIntro (.conjIntro len (moveEntries E cfg (.conjRight phys)))
    (.conjIntro (.conjIntro len (moveEntries E (mapTwo .pairCode top cfg) (.conjRight (.conjLeft rest))))
      (.conjIntro len (moveEntries E (mapTwo .pairCode L cfg) (.conjRight (.conjRight rest)))))

def unpackDrawing (e : Proof Δ (.eq z (pack log cs ann refs ms stack trees)))
    (h : Proof Δ (drawingArchive labels tape s log trees)) :
    Proof Δ (drawingArchive labels tape s (book z) (savedProofs z)) :=
  castDrawing (.refl _) (.refl _) (Annotation.head (Annotation.head e))
    (Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail e)))) h

def drawingStage (A : F) (N b out d w j z labels tape : Term n) :=
  Formula.conj (drawingArchive labels tape out (book z) (savedProofs z))
    (drawingLeaves A labels tape (board N b out j) b d w j z)

def saveDrawing (A : F) (rows : Proof Δ (atPage A N p b s d w j z))
    (h : Proof Δ (drawingStage A N b s d w j z labels tape))
    (hit : Proof Δ (mem (fst s) (pageAt N b j)))
    (e : Proof Δ (.eq t (update A j z N b d w))) :
    Proof Δ (drawingStage A N b s d w (.unary .succ j) t labels tape) := by
  have prev := Proof.conjLeft h
  have tests := Proof.conjRight h
  let f : Term n := question A
  let i := originAt N b j
  let v := Birth.fresh N (layer N b j)
  let y := savedFrame j w
  have physical := PhysicalSaved.append f i v .zero .zero y (notes z) (links z)
    (Proof.conjLeft prev) (Proof.conjLeft tests)
  have trace := ArchiveCheck.append f i v .zero .zero y (notes z) (links z)
    (Proof.conjLeft (Proof.conjRight prev)) hit (Proof.conjLeft (Proof.conjRight tests))
  have geo := GeometryArchive.append f i v .zero .zero y (notes z) (links z)
    (Proof.conjRight (Proof.conjRight prev)) hit (Proof.conjRight (Proof.conjRight tests))
  exact .conjIntro (unpackDrawing e (.conjIntro physical (.conjIntro trace geo)))
    (nextDrawing A labels tape _ rows e)

end Minimum.Build
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
