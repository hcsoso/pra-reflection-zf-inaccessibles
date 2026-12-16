import TimeTravelZF.TripAgreementProofTreeDepthCalcFinish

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

def numericAtom {j : Nat} (kind : j = 6 ∨ j = 7)
    (denied : Proof Δ (mem ctx (neg (tagTerm j f)))) :
    Proof Δ (returned N p s log stack trees ctx ann refs cs (tagTerm j f) Depth.Calc.unit
      (atom y (tagTerm j f) Depth.Calc.unit)) :=
  invoke old guard denied (Depth.Calc.plain (by omega))
    (Depth.Inspect.leaf (by omega) (Depth.Atomic.other (by omega) (by omega) (by omega) (by omega)))

def rowEq (hit : Proof Δ (mem ctx (joinCode 5 a c)))
    (denied : Proof Δ (mem ctx (neg (joinCode 5 b c)))) :
    let value := Exit.get ctx xs (joinCode 5 a c)
    Proof Δ (returned N p s log stack trees ctx ann refs cs (joinCode 5 b c) value
      (atom y (joinCode 5 b c) value)) :=
  invoke old guard denied (Depth.Calc.plain (by decide)) (Depth.Inspect.leaf (by decide)
    (Depth.Atomic.ofRow (Depth.Atomic.row (Depth.Inspect.lookup old (.conjRight guard) hit))))

def numericWitnessEq (k : Term n)
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (tagTerm 6 f))))) :
    Proof Δ (returned N p s log stack trees ctx ann refs cs (tagTerm 11 (tagTerm 6 f))
      (Depth.Calc.witness k) (Depth.Calc.tree y f k)) :=
  invoke old guard denied (Depth.Calc.treeValid k) (Depth.Calc.treeOk k)
end Guard
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
