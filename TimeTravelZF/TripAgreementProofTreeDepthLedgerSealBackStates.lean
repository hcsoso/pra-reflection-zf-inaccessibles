import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackFinite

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}


namespace Uniform

/-- Both cases describe legality at the successor of i. The return case
must retain the unmodified board and the annotation of the return. -/
def ordinary (driver : Program 4) (p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs : Term n) :=
  Formula.conj (Ledger.active driver replayGate p (.unary .succ i) g s x ctx pc w xs log stack trees ann refs ms cs labels)
    (.conj (Clear.state s log) (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))

def pending (driver : Program 4) (p i labels tape g s log stack trees t r arg out : Term n) :=
  Formula.conj (Ledger.special driver replayGate p i g s log stack trees t r arg out labels)
    (.conj (Clear.archive log) (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))

def save (old : Running Δ driver replayGate p (.unary .succ i) g s x ctx pc w xs log stack trees ann refs ms cs)
    (clr : Proof Δ (Clear.state s log))
    (active : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs)) :
    Proof Δ (ordinary driver p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs) :=
  .conjIntro (Ledger.encode old (.conjLeft (.conjLeft (.conjLeft active)))) (.conjIntro clr active)

def park (old : SpecialReturn Δ driver replayGate p i g s log stack trees t r arg out)
    (clr : Proof Δ (Clear.archive log))
    (complete : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out)) :
    Proof Δ (pending driver p i labels tape g s log stack trees t r arg out) :=
  .conjIntro (Ledger.encodeSpecial old
    (.conjLeft (.conjRight (.conjRight (.conjLeft (.conjLeft complete)))))) (.conjIntro clr complete)

def resume (ih : Successors Δ driver p i R)
    (old : Proof Δ (ordinary driver p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs)) :
    Proof Δ R :=
  ih.next (.ident Δ) (Ledger.decode (.conjLeft old)) (.conjLeft (.conjRight old)) (.conjRight (.conjRight old))

def resumeReturn (ih : Successors Δ driver p i R)
    (old : Proof Δ (pending driver p i labels tape g s log stack trees t r arg out)) :
    Proof Δ R :=
  ih.special (.ident Δ) (Ledger.decodeSpecial (.conjLeft old)) (.conjLeft (.conjRight old)) (.conjRight (.conjRight old))

set_option maxHeartbeats 3000000 in
theorem ordinaryFree (driver : Program 4) (p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs : Term n) :
    QuantifierFree (ordinary driver p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _ | exact .falsum

set_option maxHeartbeats 3000000 in
theorem pendingFree (driver : Program 4) (p i labels tape g s log stack trees t r arg out : Term n) :
    QuantifierFree (pending driver p i labels tape g s log stack trees t r arg out) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _ | exact .falsum

end Uniform
end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
