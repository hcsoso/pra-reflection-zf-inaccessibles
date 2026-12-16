import TimeTravelZF.TripAgreementProofTreeDepthDeepDown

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
namespace Deep
open Context (usable)
open Cert (sent)

variable (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (state log trees ctx xs cs))
include old guard

def common (g : Term n) (denied : Proof Δ (mem ctx (neg (Multi.commonTarget a b)))) :
    Proof Δ (returned log trees ctx ann refs cs
      (Multi.commonTarget a b) (Multi.commonArg (count s)) (roofProof y a b (count s))) :=
  invoke (Store.advance (index s g) .zero old) guard denied
    (roofValid _ _ _ _ _ _ _ _) (roof _ _ _ _)

def bank (g : Term n) (denied : Proof Δ (mem ctx (neg Fresh.banks))) :
    Proof Δ (returned log trees ctx ann refs cs Fresh.banks (Multi.bankArg (count s))
      (bankProof y (count s))) := by
  have first := Store.advance (index s g) (.numeral 2) old
  exact invoke (Store.advance (Multi.bankBase s) .zero first) guard denied
    (bankValid _ _ _ _ _ _) (banks _ _)

def supply (denied : Proof Δ (mem ctx (neg (Row.supply a b)))) :
    let entry := Bank.tokenAt ctx xs a
    let k := Term.binary numberAt y b
    Proof Δ (returned log trees ctx ann refs cs (Row.supply a b)
      (Bank.argument (count s) k entry) (Bank.bodyTree y a b (count s) k entry)) :=
  invoke (Store.advance (Bank.base (Bank.tokenAt ctx xs a)) (.binary numberAt y b) old)
    guard denied (Bank.issued _ _ _ _ _ _ _ _ _) (supplied _ _ _ _ _ _)

def rowUp (refl : Diagonal Δ s) (live : Proof Δ (Env.live (count s) (tl x)))
    (denied : Proof Δ (mem ctx (neg (Row.supply a c)))) :
    let k := Term.binary numberAt y c
    Proof Δ (returned log trees ctx ann refs cs (Row.supply a c)
      (.binary smallerValue k x) (Row.smallerTree y a c k x)) :=
  invoke old guard denied (Row.smallerValid _ refl live) (smaller _ _ _ _ _)

end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
