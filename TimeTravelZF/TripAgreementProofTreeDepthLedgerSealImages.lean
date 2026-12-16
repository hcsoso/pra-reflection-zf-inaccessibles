import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetRespond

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

namespace Seal


/-- The saved coordinate i has an actual image in the live mark history.
A default lookup at a missing slot cannot witness the equality. -/
def atImage (s d i x : Term n) :=
  Formula.conj (Travel.slot (history d) i (image d i)) (boundedSame s (image d i) x)

def witness (loc : Proof Δ (Travel.slot (history d) i w)) (edge : Proof Δ (boundedSame s w x)) :
    Proof Δ (atImage s d i x) := by
  have eq := Inputs.value loc
  exact .conjIntro (loc.eqTrans (mapOne .succ eq.symmEq))
    (.conjIntro (replaceBound (.refl _) (mapOne .succ eq.symmEq) (.conjLeft edge))
      (.conjIntro (.conjLeft (.conjRight edge))
        ((mapTwo Lists.member (.refl _) (mapTwo .pairCode eq (.refl _))).eqTrans
          (.conjRight (.conjRight edge)))))

def images (s d i j x y : Term n) :=
  Formula.conj (atImage s d i x) (atImage s d j y)

def copyImage (a b u v k z : Term n) (h : Proof Δ (atImage s d i x)) :
    Proof Δ (atImage (result s a b u v k z) (copy d (width u) (cap a)) i (plus (width u) x)) :=
  witness (copiedSlot _ _ (.conjLeft h)) (Physical.shiftSame _ _ _ _ _ _ (.conjRight h))

def shiftImages (a b u v k z : Term n) (h : Proof Δ (images s d i j x y)) :
    Proof Δ (images (result s a b u v k z) (copy d (width u) (cap a))
      i j (plus (width u) x) (plus (width u) y)) :=
  .conjIntro (copyImage _ _ _ _ _ _ (.conjLeft h)) (copyImage _ _ _ _ _ _ (.conjRight h))

def drawImages (N t k : Term n) (h : Proof Δ (images s d i j x y)) :
    Proof Δ (images (output N s t k) d i j x y) :=
  .conjIntro (.conjIntro (.conjLeft (.conjLeft h)) (drawSame _ _ _ (.conjRight (.conjLeft h))))
    (.conjIntro (.conjLeft (.conjRight h)) (drawSame _ _ _ (.conjRight (.conjRight h))))

def restoreImages (t a b v k z : Term n) (h : Proof Δ (images s d i j x y)) :
    Proof Δ (images (result t a b (snd s) v k z) d i j x y) :=
  .conjIntro (.conjIntro (.conjLeft (.conjLeft h))
    (Physical.saveSame _ _ _ _ _ _ (.conjRight (.conjLeft h))))
    (.conjIntro (.conjLeft (.conjRight h))
      (Physical.saveSame _ _ _ _ _ _ (.conjRight (.conjRight h))))

def changeImages (ok : Proof Δ (Floyd.physical s)) (h : Proof Δ (images s d i j x y))
    (l : Proof Δ (boundedSame s x a)) (r : Proof Δ (boundedSame s y b)) :
    Proof Δ (images s d i j a b) :=
  .conjIntro (.conjIntro (.conjLeft (.conjLeft h))
    (Floyd.sameTrans (.conjLeft ok) (.conjRight (.conjLeft h)) l))
    (.conjIntro (.conjLeft (.conjRight h))
      (Floyd.sameTrans (.conjLeft ok) (.conjRight (.conjRight h)) r))

def bornImage (N : Term n) (h : Proof Δ (boundedSame s i x)) :
    Proof Δ (atImage (two N s) (Birth.mark N s) i x) := by
  have edge := bornSame N .zero h
  have slot := (mapTwo Lists.lookup (freshHist (Δ := Δ) N (Birth.roof N s)) (.refl i)).eqTrans
    (rangeSlot (.conjLeft edge))
  exact witness slot (bornSame N .zero edge)

def bornImages (N : Term n) (l : Proof Δ (boundedSame s i x)) (r : Proof Δ (boundedSame s j y)) :
    Proof Δ (images (two N s) (Birth.mark N s) i j x y) :=
  .conjIntro (bornImage N l) (bornImage N r)

end Seal
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
