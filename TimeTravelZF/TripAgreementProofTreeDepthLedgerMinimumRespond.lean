import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumReceive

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

namespace Minimum.Reply

def payload (rows : Proof Δ (Context.checks N p s log w ctx xs cs)) (tag : Proof Δ (Travel.slot ctx i f)) :
    Proof Δ (Travel.slot xs i (Env.get xs i)) :=
  Inputs.available (replaceBound (Proof.conjLeft rows).symmEq (.refl _) (inside tag))

def send (A : F) (history owner : Term n)
    (h : Proof Δ (checked labels N p s log (frame w j) (question A) x c))
    (rows : Proof Δ (Context.checks N p s log (frame w j) (contextAt A j) xs cs)) :
    let i := lhs x
    let b := rhs (rhs x)
    let no := Env.get xs (.unary .succ i)
    let arg := argument i b no
    let target := offerTree A w i b no (answer A w x c) (recovered A w i no cs)
    let d := hd xs
    let receiverTree := rewritten (goal A) d w (Env.get cs .zero)
    Proof Δ (.conj (.eq (.ternary ReturnPlan.minimumReply N history (pair owner (push x xs)))
        (pair .zero (pair d arg)))
      (.conj (checked labels N p s log w (neg (goal A)) d receiverTree)
        (checked labels N p s log w (goal A) arg target))) := by
  have top := (payload rows (lookupFirst _ _)).eqTrans (mapOne .succ (Row.headSlot _))
  have receiver := readReceiver A labels rows top
  have positive := Minimum.select A xs h fun lt =>
    readEarlier A labels rows lt (payload rows (entrySlot A lt))
  exact .conjIntro (replyEq _ _ _ _ _) (.conjIntro receiver positive)

end Minimum.Reply

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
