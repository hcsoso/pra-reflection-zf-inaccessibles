import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealIssue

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

namespace Seal.Body
variable {tape more bound limit : Term n}
open TriggerDraw (verified)
open Minimum.Reply (front)

/-- Keep a single argument on the page where its mark was born. Its seal
cutoff is the birth tick, even when the surrounding tape grows later. -/
def holds (labels tape bound N p s log w f x c : Term n) :=
  let fs := push f .zero
  let xs := push x .zero
  let cs := push c .zero
  Formula.conj (Context.checks N p s log w fs xs cs)
    (.conj (Inspect.aligned s fs xs cs)
      (.conj (Deep.ok c)
        (.conj (TreeCheck.aligned labels s fs xs cs)
          (.conj (Physical.aligned s fs xs cs) (Tree.aligned labels tape bound s fs xs cs)))))

def store (arg : Proof Δ (verified labels N p s log w f x c))
    (h : Proof Δ (Tree.ok labels tape bound s c)) :
    Proof Δ (holds labels tape bound N p s log w f x c) := by
  have M := Proof.conjLeft arg
  have rest := Proof.conjRight M
  have flags := Proof.conjRight rest
  exact .conjIntro (Context.add (Context.empty _ _ _ _ _) (Context.useExact (.conjLeft M)))
    (.conjIntro (Inspect.add (Inspect.empty _) (.conjLeft rest))
      (.conjIntro (.conjLeft flags) (.conjIntro (TreeCheck.add (TreeCheck.empty _ _) (.conjRight flags))
        (.conjIntro (Physical.add (Physical.empty _) (.conjRight arg))
          (Tree.add (Tree.empty _ _ _ _) h)))))

def read (h : Proof Δ (holds labels tape bound N p s log w f x c)) :
    Proof Δ (.conj (Context.equalEnv w (Context.owner c))
      (.conj (verified labels N p s log (Context.owner c) f x c)
        (Tree.ok labels tape bound s c))) := by
  have src := Context.take (front (Proof.conjLeft h))
  have checks := Proof.conjRight h
  have rest := Proof.conjRight checks
  have flags := Proof.conjRight rest
  have tail := Proof.conjRight flags
  exact .conjIntro (.conjRight src) (.conjIntro
    (.conjIntro (.conjIntro (.conjLeft src)
      (.conjIntro ((Inspect.testEq _ _ _ _).symmEq.eqTrans (front (.conjLeft checks)))
        (.conjIntro (.conjLeft rest)
          ((TreeCheck.testEq _ _ _ _ _).symmEq.eqTrans (front (.conjLeft flags))))))
      ((Physical.testEq _ _ _ _).symmEq.eqTrans (front (.conjLeft tail))))
    ((Tree.testEq _ _ _ _ _ _ _).symmEq.eqTrans (front (.conjRight tail))))

def append (a : Term n) (h : Proof Δ (holds labels tape bound N p s log w f x c)) :
    Proof Δ (holds labels tape bound N p s (snoc log a) w f x c) :=
  .conjIntro (Move.append a (.conjLeft h)) (.conjRight h)

end Seal.Body
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
