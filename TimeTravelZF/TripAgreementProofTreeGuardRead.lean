import TimeTravelZF.TripAgreementProofTreeGuardDraw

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
namespace Guard
open Context (checks)
open Cert.Vault.Special
open Annotation (origin counter)
open Track.Batch
variable {ctx xs cs stack trees ms ann refs pc orig : Term n}

open Exit (neg)
open Inputs (pick)
open Cert (sent)
open Depth (atom atomValid)
variable {arg : Term n}

open Depth (roofProof bankProof roofValid bankValid Diagonal)
variable (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (state N p s log stack trees ctx xs cs))
include old guard

def bankMember (hit : Proof Δ (mem ctx (joinCode 1 b a)))
    (slots : Proof Δ (.eq (hd (Exit.get ctx xs (joinCode 1 b a))) (.numeral 1)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (Depth.Row.atZero b))))) :
    let x := Exit.get ctx xs (joinCode 1 b a)
    Proof Δ (returned N p s log stack trees ctx ann refs cs (tagTerm 11 (Depth.Row.atZero b))
      (.unary (rowValue false) x) (Depth.Row.bankTree y b x)) :=
  invoke old guard denied (Depth.Row.bankValid _) (Depth.Inspect.bankRead
    (Depth.Atomic.member (Depth.Inspect.lookup old (.conjRight guard) hit) slots))

def rowDown (hit : Proof Δ (mem ctx (joinCode 1 b a)))
    (slots : Proof Δ (.eq (hd (Exit.get ctx xs (joinCode 1 b a))) (.numeral 1)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (joinCode 9 (Depth.Row.below c) (Depth.Row.atZero b)))))) :
    let x := Exit.get ctx xs (joinCode 1 b a)
    Proof Δ (returned N p s log stack trees ctx ann refs cs
      (tagTerm 11 (joinCode 9 (Depth.Row.below c) (Depth.Row.atZero b)))
      (.unary (rowValue true) x) (Depth.Row.downTree y b c x)) :=
  invoke old guard denied (Depth.Row.downValid _) (Depth.Inspect.rowRead
    (Depth.Atomic.member (Depth.Inspect.lookup old (.conjRight guard) hit) slots))
end Guard
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
