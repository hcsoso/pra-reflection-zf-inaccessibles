import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetRequests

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

open Support.Check.Origin (Side Answer)
open Support.Check.Scope (bodyOf argsOf)

def parts (labels N p s log t arg out : Term n) (m : Nat) :=
  let v := Context.owner out
  let u := Mixed.boardFor s t
  let x := sent (origin t) arg
  let c := bodyOf (Annotation.frame t)
  let d := colMatrix (snd c)
  Formula.conj (Context.equalEnv (Mixed.frameFor t) v) (match m with
    | 3 => request labels N p u log v (joinCode 1 .zero .one) (neg (insMatrix c)) x out
    | 4 => triple labels N p u log v (joinCode 2 .zero .one)
        (insMatrix c) (neg (joinCode 1 .zero .one)) x out
    | _ => triple labels N p u log v (joinCode 1 .zero (plus (fst c) (.numeral 2)))
        (tagTerm 10 d) (neg (tagTerm 10 (targetJoin (joinCode 1 .zero (.numeral 2)) d))) x out)

/-- Each continuation receives the recorded source and the actual proof components
from the same occurrence, including the negative continuation. -/
def Read.requests (D : Read Δ N s labels (sourceF r) t r)
    (old : Proof Δ (Store.returned N p s log stack trees (Mixed.frameFor t) t r arg out))
    (h : Proof Δ (atReturn labels N p s log stack trees t r arg out))
    (left : Side (tag t 3 :: Δ) N s labels (sourceF r) t r (leftHole (bodyOf (Annotation.frame t))) →
      Proof (tag t 3 :: Δ) (parts labels N p s log t arg out 3) → Proof (tag t 3 :: Δ) R)
    (right : Side (tag t 4 :: Δ) N s labels (sourceF r) t r (rightHole (bodyOf (Annotation.frame t))) →
      Proof (tag t 4 :: Δ) (parts labels N p s log t arg out 4) → Proof (tag t 4 :: Δ) R)
    (collect : let w := Annotation.frame t
               let b := bodyOf w
               Answer (tag t 5 :: Δ) N s (sourceF r) t r (colHole (fst b) (snd b)) (snd b) .one →
               Proof (tag t 5 :: Δ) (Travel.slot (argsOf w) (fst b) (Support.Check.chosen w)) →
               Proof (tag t 5 :: Δ) (parts labels N p s log t arg out 5) → Proof (tag t 5 :: Δ) R) :
    Proof Δ R :=
  D.classify
    (fun L => left L (receive (PRA.under _ old) (PRA.under _ h) L.reply.source))
    (fun B => right B (receiveThree (PRA.under _ old) (PRA.under _ h) B.reply.source))
    (fun C hit => collect C hit (receiveThree (PRA.under _ old) (PRA.under _ h) C.source))

end SetLog
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
