import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumLookup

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

namespace Minimum
def respond (A : F) (d b : Term n)
    (h : Proof Δ (checked labels N p s log (frame w j) (question A) x c))
    (available : Proof Δ (Internal.lower j (.unary .succ (lhs x))) →
      Proof Δ (checked labels N p s log (frame w (lhs x)) (neg (question A))
        (recordAt d b w (lhs x)) z)) (history owner : Term n) :
    let i := lhs x
    let proof := rhs (rhs x)
    let denial := recordAt d b w i
    let arg := argument i proof denial
    let target := offerTree A w i proof denial (answer A w x c) z
    Proof Δ (.conj (.eq (.ternary ReturnPlan.minimumReply N history
        (pair owner (push x (stackAt d b w j)))) (pair .zero (pair d arg)))
      (checked labels N p s log w (goal A) arg target)) := by
  have desc := descend A h
  have lt := Proof.conjLeft desc
  let slots := stackAt d b w j
  have select₀ := (selectEq (Δ := Δ) slots (lhs x) (rhs (rhs x))).symmEq.eqTrans
    (selectRecord d b w _ lt)
  exact .conjIntro ((replyEq _ _ _ _ _).eqTrans (mapTwo .pairCode (.refl _) select₀))
    (offer A (.conjRight desc) (available lt))

def initialOffer (A : F) (t : Num) (d b : Term n)
    (h : Proof Δ (checked labels N p s log w (val (form (A.instN t))) x c))
    (available : Proof Δ (checked labels N p s log (frame w (Truth.value w t)) (neg (question A))
      (recordAt d b w (Truth.value w t)) z)) :
    let i := Truth.value w t
    let denial := recordAt d b w i
    let arg := argument i x denial
    let target := offerTree A w i x denial (NumericLift.rebuild A (frame w i) x c) z
    Proof Δ (.conj (.eq (.ternary ReturnPlan.selectPlan (stackAt d b w (.unary .succ i)) i x)
        (pair d arg)) (checked labels N p s log w (goal A) arg target)) :=
  .conjIntro (selectRecord d b w x (withinSelf _)) (offer A (start A t h) available)
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
