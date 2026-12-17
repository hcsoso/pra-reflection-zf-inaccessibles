import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealStepsReach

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

namespace Seal.TraceOrder
open Bank (trace)

def height (x : Term n) := size (tl (tl x))
def valid (s i x : Term n) :=
  Formula.conj (Steps.valid s (Chain.base x (height x)) (height x))
    (boundedSame s (hd (tl x)) i)

def sameAt (l : Proof Δ (.eq a b)) (r : Proof Δ (.eq i j)) (h : Proof Δ (boundedSame s a i)) :
    Proof Δ (boundedSame s b j) :=
  .conjIntro (replaceBound (.refl _) (mapOne .succ l) (.conjLeft h))
    (.conjIntro (replaceBound (.refl _) (mapOne .succ r) (.conjLeft (.conjRight h)))
      ((mapTwo Lists.member (.refl _) (mapTwo .pairCode l.symmEq r.symmEq)).eqTrans
        (.conjRight (.conjRight h))))

def indices (eq : Proof Δ (.eq (tl x) (trace a k))) :
    Proof Δ (.conj (.eq (height x) k) (.eq (Chain.base x (height x)) a)) := by
  have len := (mapOne Lists.size ((tailEqOf eq).eqTrans (tailEq _ _))).eqTrans (trailLength _ _)
  have top := (headEqOf eq).eqTrans (headEq _ _)
  exact .conjIntro len ((mapTwo .sub top len).eqTrans (cancelAdd _ _))

def pack (eq : Proof Δ (.eq (tl x) (trace a k))) (h : Proof Δ (Steps.valid s a k))
    (top : Proof Δ (boundedSame s (plus a k) i)) : Proof Δ (valid s i x) := by
  have idx := indices eq
  exact .conjIntro ((mapTwo (Inputs.check Steps.test) (.conjLeft idx)
    (mapTwo .pairCode (.refl _) (.conjRight idx))).eqTrans h)
    (sameAt ((headEqOf eq).eqTrans (headEq _ _)).symmEq (.refl _) top)

def unpack (eq : Proof Δ (.eq (tl x) (trace a k))) (h : Proof Δ (valid s i x)) :
    Proof Δ (.conj (Steps.valid s a k) (boundedSame s (plus a k) i)) := by
  have idx := indices eq
  exact .conjIntro ((mapTwo (Inputs.check Steps.test) (Proof.conjLeft idx).symmEq
    (mapTwo .pairCode (.refl _) (Proof.conjRight idx).symmEq)).eqTrans (.conjLeft h))
    (sameAt ((headEqOf eq).eqTrans (headEq _ _)) (.refl _) (.conjRight h))

def draw (N y k : Term n) (h : Proof Δ (valid s i x)) : Proof Δ (valid (output N s y k) i x) :=
  .conjIntro (Steps.draw _ _ _ (.conjLeft h)) (drawSame _ _ _ (.conjRight h))

def restore (t b d v j z : Term n) (h : Proof Δ (valid s i x)) :
    Proof Δ (valid (result t b d (snd s) v j z) i x) :=
  .conjIntro (Steps.restore _ _ _ _ _ _ (.conjLeft h))
    (Physical.saveSame _ _ _ _ _ _ (.conjRight h))

def transfer (cl : Proof Δ (Floyd.boardClosed s)) (e : Proof Δ (boundedSame s i j))
    (h : Proof Δ (valid s i x)) : Proof Δ (valid s j x) :=
  .conjIntro (.conjLeft h) (Floyd.sameTrans cl (.conjRight h) e)

def paste (b d u v j z : Term n) (chain : Proof Δ (Chain.valid labels s x k))
    (h : Proof Δ (valid s i x)) :
    Proof Δ (valid (result s b d u v j z) (plus (width u) i) (.binary sendCode x (width u))) := by
  have eq := Proof.conjLeft (Proof.conjRight chain)
  have parts := unpack eq h
  exact pack (sendTrace _ (.conjLeft chain) eq) (Steps.paste _ _ _ _ _ _ (.conjLeft parts))
    (sameAt (addAssoc _ _ _).symmEq (.refl _) (Physical.shiftSame _ _ _ _ _ _ (.conjRight parts)))

def earlier (ok : Proof Δ (Floyd.physical s)) (diag : Diagonal Δ s)
    (chain : Proof Δ (Chain.valid labels s x j)) (h : Proof Δ (valid s i x))
    (lt : Proof Δ (Internal.lower j (.unary .succ k))) :
    Proof Δ (.conj (boundedEdge s (Row.selected k x) i)
      (valid s (Row.selected k x) (tagTerm 1 (Row.suffix k x)))) := by
  have eq := Proof.conjLeft (Proof.conjRight chain)
  have parts := unpack eq h
  have short := exactSuffix eq lt
  have pt := (headEqOf short).eqTrans (headEq _ _)
  have path := Steps.earlier (.conjLeft ok) (.conjLeft parts) lt
  have edge := Floyd.replaceRight ok path (.conjRight parts)
  exact .conjIntro (TriggerDraw.shiftEdge pt.symmEq (.refl _) edge)
    (pack ((tailEq _ _).eqTrans short) (Steps.shorten (.conjLeft parts) (withinPrev lt))
      (sameAt (.refl _) pt.symmEq (Physical.forward (diag (.conjLeft path)))))

end Seal.TraceOrder
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
