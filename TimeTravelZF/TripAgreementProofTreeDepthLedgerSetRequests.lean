import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetOpen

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

/-- Retain the identities of the witness, both components and their proof trees. -/
def request (labels N p s log w f g x c : Term n) :=
  let v := Env.extended false w (lhs x)
  Formula.conj (.eq x (tagTerm 3 (pair (lhs x) (rhs x))))
    (.conj (agrees s (lhs x) (lhs x))
      (.conj (.eq (rhs x) (evidencePair (lhs (rhs x)) (rhs (rhs x))))
        (.conj (verified labels N p s log v f (lhs (rhs x)) (lhs (lhs c)))
          (verified labels N p s log v g (rhs (rhs x)) (rhs (lhs c))))))

def receive (old : Proof Δ (Store.returned N p s log stack trees (Mixed.frameFor t) t r arg out))
    (h : Proof Δ (atReturn labels N p s log stack trees t r arg out))
    (e : Proof Δ (.eq (sourceF r) (tagTerm 10 (targetJoin a b)))) :
    Proof Δ (.conj (Context.equalEnv (Mixed.frameFor t) (Context.owner out))
      (request labels N p (Mixed.boardFor s t) log
        (Context.owner out) a b (sent (origin t) arg) out)) := by
  have head := incoming old h e
  have data := unpack (Proof.conjRight head)
  exact .conjIntro (.conjLeft head) (.conjIntro (.conjLeft data)
    (.conjIntro (.conjLeft (.conjRight data)) (separate (.conjRight (.conjRight data)))))

def triple (labels N p s log w a b d x c : Term n) :=
  let v := Env.extended false w (lhs x)
  let y := rhs (rhs x)
  let z := rhs (lhs c)
  Formula.conj (request labels N p s log w a (targetJoin b d) x c)
    (.conj (.eq y (evidencePair (lhs y) (rhs y)))
      (.conj (verified labels N p s log v b (lhs y) (lhs z))
        (verified labels N p s log v d (rhs y) (rhs z))))

def receiveThree (old : Proof Δ (Store.returned N p s log stack trees (Mixed.frameFor t) t r arg out))
    (h : Proof Δ (atReturn labels N p s log stack trees t r arg out))
    (e : Proof Δ (.eq (sourceF r) (tagTerm 10 (targetJoin a (targetJoin b d))))) :
    Proof Δ (.conj (Context.equalEnv (Mixed.frameFor t) (Context.owner out))
      (triple labels N p (Mixed.boardFor s t) log
        (Context.owner out) a b d (sent (origin t) arg) out)) := by
  have head := receive old h e
  have data := Proof.conjRight head
  exact .conjIntro (.conjLeft head) (.conjIntro data
    (separate (.conjRight (.conjRight (.conjRight (.conjRight data))))))

end SetLog
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
