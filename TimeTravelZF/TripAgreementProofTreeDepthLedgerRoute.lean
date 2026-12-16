import TimeTravelZF.TripAgreementProofTreeDepthLedgerCompare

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
variable {idx o : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Facts
open ObjectWalk.Joint (probe mask forced present)
open Color.Checked (state)
open Annotation (keyData markData origin markDot)

def linked (s t i j : Term n) :=
  agrees (Mixed.boardFor s t) i (plus (width (Annotation.page t)) j)

def connect (old : Proof Δ (state s))
    (r : Proof Δ (ObjectWalk.Nested.ready s (Annotation.page t) (keyData t) (Annotation.pivot t) h x m))
    (a : Proof Δ (agrees s (Env.get m i) (Env.get y j)))
    (b : Proof Δ (agrees probe (Env.get (mask m) i) (Env.get (mask y) j))) :
    Proof Δ (linked s t (Env.get x i) (Env.get y j)) := by
  have e := mapTwo getDefault (Proof.conjRight r).symmEq (.refl i)
  have pos := ObjectWalk.Joint.present (e.eqTrans (.conjLeft (forced b)))
  have data := ObjectWalk.Nested.read (Proof.conjLeft r) pos
  have self := Color.Checked.read (Proof.conjRight old) (Proof.conjLeft (Proof.conjRight a))
  exact ObjectWalk.Nested.connect _ _ _ data a self

def routePair {idx : Nat} (lo : idx ≤ 2) (old : Proof Δ (state s)) (r : Proof Δ (ObjectWalk.Nested.route s t h x m y f g))
    (tag : Proof Δ (.eq (hd f) (.numeral idx))) :
    Proof Δ (.conj (linked s t (Env.get x (lhs f)) (Env.get y (lhs g)))
      (linked s t (Env.get x (rhs f)) (Env.get y (rhs g)))) := by
  have a := pairPoints lo (Proof.conjLeft (Proof.conjRight r)) tag
  have b := pairPoints lo (Proof.conjRight (Proof.conjRight r)) tag
  exact .conjIntro (connect old (.conjLeft r) (.conjLeft a) (.conjLeft b))
    (connect old (.conjLeft r) (.conjRight a) (.conjRight b))

def routeSingle {idx : Nat} (lo : 3 ≤ idx) (hi : idx ≤ 4) (old : Proof Δ (state s))
    (r : Proof Δ (ObjectWalk.Nested.route s t h x m y f g))
    (tag : Proof Δ (.eq (hd f) (.numeral idx))) :
    Proof Δ (linked s t (Env.get x (tl f)) (Env.get y (tl g))) :=
  connect old (.conjLeft r) (single lo hi (.conjLeft (.conjRight r)) tag)
    (single lo hi (.conjRight (.conjRight r)) tag)

def routeRow (old : Proof Δ (state s)) (r : Proof Δ (ObjectWalk.Nested.route s t h x m y f g))
    (tag : Proof Δ (.eq (hd f) (.numeral 5))) :
    Proof Δ (linked s t (Env.get x (rhs f)) (Env.get y (rhs g))) :=
  connect old (.conjLeft r) (rowPoint (.conjLeft (.conjRight r)) tag)
    (rowPoint (.conjRight (.conjRight r)) tag)
end Facts

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
