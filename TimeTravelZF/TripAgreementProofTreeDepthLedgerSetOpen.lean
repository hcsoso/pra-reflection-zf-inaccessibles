import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetSplit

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

open Support.Check.Origin (insMatrix colMatrix)
open Minimum.Reply (front)
open Cert (sent)
open Annotation (origin)
variable {arg out : Term n}

/-- Read exactly the proof at the head of the resumed context. -/
def incoming (old : Proof Δ (Store.returned N p s log stack trees (Mixed.frameFor t) t r arg out))
    (h : Proof Δ (atReturn labels N p s log stack trees t r arg out))
    (e : Proof Δ (.eq (sourceF r) f)) :
    Proof Δ (.conj (Context.equalEnv (Mixed.frameFor t) (Context.owner out))
      (verified labels N p (Mixed.boardFor s t) log
        (Context.owner out) f (sent (origin t) arg) out)) := by
  have head := Context.take (Inputs.change e (.refl _) (.refl _) (front (Store.current old)))
  have now := Proof.conjRight (Proof.conjRight h)
  have joint := Proof.conjLeft now
  have safe := front (Proof.conjRight (Joint.guard joint))
  have sound := front (Proof.conjRight (Joint.sound joint))
  have ledger := front (State.active (Joint.book joint))
  have phys := front (Physical.State.active (.conjLeft (.conjRight now)))
  exact .conjIntro (.conjRight head) (.conjIntro (.conjIntro (.conjLeft head)
    (.conjIntro ((Inspect.testEq _ _ _ _).symmEq.eqTrans safe)
      (.conjIntro ((Deep.testEq _ _ _).symmEq.eqTrans sound)
        ((TreeCheck.testEq _ _ _ _ _).symmEq.eqTrans ledger))))
    ((Physical.testEq _ _ _ _).symmEq.eqTrans phys))

def unpack (h : Proof Δ (verified labels N p s log w (tagTerm 10 f) x c)) :
    Proof Δ (.conj (.eq x (tagTerm 3 (pair (lhs x) (rhs x))))
      (.conj (agrees s (lhs x) (lhs x))
        (verified labels N p s log (Env.extended false w (lhs x)) f (rhs x) (lhs c)))) := by
  have tree := Proof.conjLeft (Proof.conjLeft h)
  have obj := ProofTree.object tree
  have rest := Proof.conjRight (Proof.conjLeft h)
  exact .conjIntro (.conjLeft obj) (.conjIntro (.conjLeft (.conjRight obj))
    (.conjIntro (.conjIntro (.conjRight (.conjRight obj))
      (.conjIntro (Inspect.unpackObject tree (.conjLeft rest))
        (.conjIntro (Deep.unpackObject tree (.conjLeft (.conjRight rest)))
          (TreeCheck.unpackObject tree (.conjRight (.conjRight rest))))))
      (Physical.unpackObject tree (.conjRight h))))

def separate (h : Proof Δ (verified labels N p s log w (targetJoin f g) x c)) :
    Proof Δ (.conj (.eq x (evidencePair (lhs x) (rhs x)))
      (.conj (verified labels N p s log w f (lhs x) (lhs c))
        (verified labels N p s log w g (rhs x) (rhs c)))) := by
  have tree := Proof.conjLeft (Proof.conjLeft h)
  have data := ProofTree.split tree
  have rest := Proof.conjRight (Proof.conjLeft h)
  have I := Inspect.split tree (.conjLeft rest)
  have D := Deep.split tree (.conjLeft (.conjRight rest))
  have L := TreeCheck.split tree (.conjRight (.conjRight rest))
  have P := Physical.split tree (.conjRight h)
  exact .conjIntro (.conjLeft data) (.conjIntro
    (.conjIntro (.conjIntro
      (ProofTree.relabel (.refl _) (pairFields.left f g) (.refl _) (.conjLeft (.conjRight data)))
      (.conjIntro (.conjLeft I) (.conjIntro (.conjLeft D) (.conjLeft L)))) (.conjLeft P))
    (.conjIntro (.conjIntro
      (ProofTree.relabel (.refl _) (pairFields.right f g) (.refl _) (.conjRight (.conjRight data)))
      (.conjIntro (.conjRight I) (.conjIntro (.conjRight D) (.conjRight L)))) (.conjRight P)))

end SetLog
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
