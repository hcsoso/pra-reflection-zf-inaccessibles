import TimeTravelZF.TripAgreementProofTreeGuardGraph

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

def common (g : Term n) (denied : Proof Δ (mem ctx (neg (Multi.commonTarget a b)))) :
    Proof Δ (returned N p (Reindex.board N g s) log stack trees ctx ann refs cs
      (Multi.commonTarget a b) (Multi.commonArg (count s)) (roofProof y a b (count s))) :=
  invoke (Store.advance (index s g) .zero old)
    (advance _ _ guard (Store.current old)) denied
    (roofValid _ _ _ _ _ _ _ _) (Depth.Inspect.roofStart N s g y a b)

def bank (g : Term n) (denied : Proof Δ (mem ctx (neg Fresh.banks))) :
    Proof Δ (returned N p (Multi.bankBoard N s g) log stack trees ctx ann refs cs
      Fresh.banks (Multi.bankArg (count s)) (bankProof y (count s))) := by
  have first := Store.advance (index s g) (.numeral 2) old
  have saved := advance (index s g) (.numeral 3) guard (Store.current old)
  exact invoke (Store.advance (Multi.bankBase s) .zero first)
    (advance _ _ saved (Store.current first)) denied
    (bankValid _ _ _ _ _ _) (Depth.Inspect.bankStart N s g y)

def supply (hit : Proof Δ (mem ctx (tagTerm 4 a)))
    (denied : Proof Δ (mem ctx (neg (Depth.Row.supply a b)))) :
    let entry := Depth.Bank.tokenAt ctx xs a
    let k := Term.binary numberAt y b
    let next := output N s (Depth.Bank.base entry) (.unary .succ k)
    Proof Δ (returned N p next log stack trees ctx ann refs cs (Depth.Row.supply a b)
      (Depth.Bank.argument (count s) k entry) (Depth.Bank.bodyTree y a b (count s) k entry)) := by
  have safe := Depth.Atomic.bank (Depth.Inspect.lookup old (Proof.conjRight guard) hit)
  exact invoke (Store.advance (Depth.Bank.base (Depth.Bank.tokenAt ctx xs a)) (.binary numberAt y b) old)
    (advance _ _ guard (Store.current old)) denied
    (Depth.Bank.issued _ _ _ _ _ _ _ _ _) (Depth.Inspect.supply _ _ safe)

def rowUp (hit : Proof Δ (mem ctx (joinCode 5 b a))) (refl : Diagonal Δ s)
    (denied : Proof Δ (mem ctx (neg (Depth.Row.supply a c)))) :
    let k := Term.binary numberAt y c
    let x := Exit.get ctx xs (joinCode 5 b a)
    Proof Δ (returned N p s log stack trees ctx ann refs cs (Depth.Row.supply a c)
      (.binary smallerValue k x) (Depth.Row.smallerTree y a c k x)) := by
  have safe := Depth.Atomic.row (Depth.Inspect.lookup old (Proof.conjRight guard) hit)
  exact invoke old guard denied (Depth.Row.smallerValid _ refl (.conjRight safe))
    (Depth.Inspect.smaller _ safe)
end Guard
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
