import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularPage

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

namespace Seal.Regular
open TriggerDraw

def note (N g s a y d m : Term n) :=
  let q := base N g s y
  let j := count q
  Annotation.encode j (.unary .succ j) j (fresh N q) (Birth.mark N q)
    (sheet N g s y) (fresh N q) .zero .zero (frame a y) (stash d m)

def register (N g s a y d m log f ctx ann refs : Term n) :=
  let q := base N g s y
  Mixed.insert log f (count q) (fresh N q) .zero (frame a y)
    (sheet N g s y) ctx (stash d m) ann refs

def access (p a y d m log ctx ann refs : Term n)
    (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (paid : Proof Δ (Internal.lower N (Funding.required f))) :
    Mixed.Access Δ N p (offered N g s y) (register N g s a y d m log f ctx ann refs)
      f (saved s a y d m) (note N g s a y d m) (Links.ref (size log) f ctx ann refs) :=
  ⟨Mixed.changePayload (savedEq y a d m ok pos)
    (Minimum.stackTicket p .zero (frame a y) (stash d m) (countNext N (base N g s y) .zero)
      (Cert.Vault.Special.issue (pinned N g s y) (Anchor.index s g) paid)),
    Minimum.stackHit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
