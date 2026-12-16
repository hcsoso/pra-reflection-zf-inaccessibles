import TimeTravelZF.TripAgreementProofTreeDepthLedgerTrigger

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

namespace TriggerDraw
open Support (clock)
open Support.Check.Origin (stampAt insertionTape collectionTape leftHole rightHole colHole)

def insertion (x y c : Term n)
    (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (joint : Proof Δ (checks labels N p s log stack trees ctx xs cs)) :
    let u := post N s x .zero
    let v := post N u y .zero
    let L := frameAt w (count s) (clock s) c 3 1
    let R := frameAt w (count s) (clock s) c 4 1
    let logL := Mixed.after N u y log (leftHole c) L
    let logR := Mixed.after N v y logL (rightHole c) R
    Proof Δ (checks (insertionTape labels c (Env.obj w)) N p (post N v y .zero)
      logR (snoc (snoc stack .zero) .zero) (snoc (snoc trees .zero) .zero) ctx xs cs) := by
  have first := Store.advance x .one old
  let L := frameAt w (count s) (clock s) c 3 1
  have second := Store.trigger y (leftHole c) L first
  have left := trigger y (leftHole c) L first (stamp x c old joint)
  exact trigger y _ _ second left

def collection (x a c : Term n)
    (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (joint : Proof Δ (checks labels N p s log stack trees ctx xs cs)) :
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) (clock s) (pair a c) 5 5
    let log' := Mixed.after N u x log (colHole a c) fr
    Proof Δ (checks (collectionTape labels) N p (post N u x .zero)
      log' (snoc stack .zero) (snoc trees .zero) ctx xs cs) :=
  trigger _ _ _ (Store.advance x (.numeral 3) old)
    (Joint.advance joint x (.numeral 4) (Store.current old))

end TriggerDraw

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
