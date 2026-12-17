import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularOutgoing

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

open Track.Batch (noteAt refAt)
variable {tape m ann₀ refs₀ ms₀ cs₀ : Term n}

def Entry.combine (L : Entry Δ labels tape N p s log w f x a)
    (R : Entry Δ labels tape N p s log w h y b) :
    Entry Δ labels tape N p s log w (joinCode 9 f h) (evidencePair x y)
      (pairProof w f h x y a b) :=
  ⟨TriggerDraw.join L.proof R.proof, Tree.combine L.record R.record,
    Geometry.combine L.geometry R.geometry⟩

def Entry.object (self : Proof Δ (agrees s y y))
    (body : Entry Δ labels tape N p s log (Env.extended false w y) f x a) :
    let F := tagTerm 10 f
    let X := tagTerm 3 (pair y x)
    Entry Δ labels tape N p s log w F X (node (header F X w .zero) a .zero) :=
  ⟨TriggerDraw.witness self body.proof,Tree.object body.record,Geometry.object body.geometry⟩

def witnessTree (N g s w i y d m log b : Term n) :=
  let a := Facts.pt w i
  let v := Env.extended false w y
  let f := joinCode 1 .zero (plus i .one)
  let x := saved s a y d m
  let r := address log b (memberTree a y m)
  let right := Minimum.denialTree (overlap i) x v (note N g s a y d m) r (Env.obj (frame a y))
  node (header (target i) (argument s a y d m) w .zero)
    (pairProof v f (neg (overlap i)) m x (Depth.atom v f m) right) .zero

def issue (i : Nat) (p d log b : Term n)
    (ok : Proof Δ (Anchor.valid N g s))
    (pos : Proof Δ (nonzeroTerm (amount s))) (cap : Proof Δ (Internal.lower N (.numeral 2)))
    (valid : Proof Δ (Inputs.inRange (Env.obj w) (.numeral i)))
    (edge : Proof Δ (boundedEdge (pinned N g s y) y (Facts.pt w (.numeral i))))
    (self : Proof Δ (agrees (offered N g s y) y y))
    (e : Evidence Δ labels tape (offered N g s y) y (Facts.pt w (.numeral i)) m) :
    let a := Facts.pt w (.numeral i)
    let l := insertedLog N g s a y d m log b (memberTree a y m)
    Entry Δ labels tape N p (offered N g s y) l w (target (.numeral i))
      (argument s a y d m) (witnessTree N g s w (.numeral i) y d m log b) := by
  have ticket := held p d m log b (memberTree (Facts.pt w (.numeral i)) y m) ok pos cap edge
  have call := outgoing i valid ticket (readyFrame N edge d m)
  exact Entry.object self (Entry.combine (Evidence.body N p _ e) (denialEntry labels tape call))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
