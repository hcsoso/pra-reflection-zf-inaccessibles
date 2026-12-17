import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackPermit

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

open Support (inc)
open Inputs (inRange bundle witness)

def inputsLive (early : Proof Δ (Env.live q h)) :
    Proof Δ (Env.live (inc q) (push q h)) :=
  Env.extend (withinSelf _) (Env.enlarge early (fitOfGap (one q)))

def initialRows (src : Support.Evidence Δ N s q k b u)
    (board : Proof Δ (Color.Checked.state s)) (early : Proof Δ (Env.live (inc q) h)) :
    Proof Δ (ObjectWalk.Mixed.exactRows s u (keyPoint N q k) (keyPoint N q k) h h h) := by
  refine .conjIntro (Inputs.build (.refl _) (.refl _) (.impIntro ?_))
    (Inputs.build (.refl _) (.refl _) (.impIntro ?_))
  · let i := (Inputs.witness (Inputs.inspect (Rows.test true)) (size h)
        (Inputs.bundle (Rows.positions s u (keyPoint N q k) (keyPoint N q k)) h h h))
    have bound := Env.everyIndex (PRA.under (inRange h i) early) i
    have loc := (mapTwo Lists.lookup (historyOne N (inc q) (inc k)) (Proof.refl _)).eqTrans (rangeSlot bound)
    have past := extendBound (PRA.under _ (inside src.before)) bound
    have live := extendBound (PRA.under _ (inside src.now)) bound
    have self := Color.Checked.read (PRA.under _ (Proof.conjRight board)) live
    exact Rows.encode (link loc loc past live live (.conjLeft (.conjRight (.conjRight self))))
  · let i := Inputs.witness (Inputs.inspect Rows.lookupTest) (size h) (Inputs.bundle (history (keyPoint N q k)) h h h)
    have bound := Env.everyIndex (PRA.under (inRange h i) early) i
    exact Rows.lookupRow ((mapTwo Lists.lookup (historyOne N (inc q) (inc k)) (.refl _)).eqTrans (rangeSlot bound))

def openedRows (x : Term n) (src : Support.Evidence Δ N s q k b u)
    (board : Proof Δ (Color.Checked.state s)) (early : Proof Δ (Env.live q h)) :
    let t := indexNote N q k u
    let ps := push q h
    Proof Δ (ObjectWalk.Nested.ready s (Annotation.page t) (Annotation.keyData t) (Annotation.pivot t)
      (push .zero ps) (push (plus (width (Annotation.page t)) x) ps) (push x ps)) := by
  have saved := ObjectWalk.Mixed.onEncoded (inc q) (inc (inc q)) (inc q) (markPoint N q k)
    .zero .zero .zero .zero (initialRows src board (inputsLive early))
  exact ObjectWalk.Nested.openAt x (ObjectWalk.Nested.beginAt (.conjIntro saved (.refl _)))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
