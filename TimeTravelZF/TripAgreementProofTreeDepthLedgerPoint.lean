import TimeTravelZF.TripAgreementProofTreeDepthLedgerEdge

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

def point (s i : Term n) := Env.get (dots s) i
def timeAt (s i : Term n) := Travel.stamp (point s i)
def flagAt (s i : Term n) := fst (point s i)
def nameAt (labels s i : Term n) := Env.get labels (timeAt s i)
def tagged (labels s i mark : Term n) :=
  Formula.conj (.eq (flagAt s i) .zero) (Travel.slot labels (timeAt s i) mark)
def member (labels s i x : Term n) := edge (flagAt s i) (nameAt labels s i) x
def related (s i t j : Term n) :=
  Formula.conj (.eq (flagAt s i) (flagAt t j)) (.eq (timeAt s i) (timeAt t j))

def coordinates (src : Proof Δ (Travel.slot (dots s) i a))
    (dst : Proof Δ (Travel.slot (dots t) j b))
    (e : Proof Δ (.eq (fst a) (fst b))) (d : Proof Δ (.eq (Travel.stamp a) (Travel.stamp b))) :
    Proof Δ (related s i t j) := by
  have left := Inputs.value src
  have right := (Inputs.value dst).symmEq
  exact .conjIntro ((mapOne .leftCode left).eqTrans (e.eqTrans (mapOne .leftCode right)))
    ((mapOne .leftCode (mapOne .rightCode left)).eqTrans
      (d.eqTrans (mapOne .leftCode (mapOne .rightCode right))))

def copied (src : Proof Δ (Travel.slot (dots s) i a))
    (dst : Proof Δ (Travel.slot (dots t) j (Travel.copy a k b))) :
    Proof Δ (related s i t j) :=
  coordinates src dst (carried a k b).flag.symmEq (carried a k b).time.symmEq

def moveTag (e : Proof Δ (related s i t j)) (h : Proof Δ (tagged labels s i mark)) :
    Proof Δ (tagged labels t j mark) :=
  .conjIntro ((Proof.conjLeft e).symmEq.eqTrans (.conjLeft h))
    ((mapTwo Lists.lookup (.refl _) (Proof.conjRight e).symmEq).eqTrans (.conjRight h))

def moveEdge (e : Proof Δ (related s i t j)) (h : Proof Δ (member labels s i x)) :
    Proof Δ (member labels t j x) :=
  change (.conjLeft e) (mapTwo getDefault (.refl _) (.conjRight e)) h

def issue (tag : Proof Δ (tagged labels s i mark)) (h : Proof Δ (edge .zero mark x)) :
    Proof Δ (member labels s i x) :=
  change (Proof.conjLeft tag).symmEq (Inputs.value (Proof.conjRight tag)).symmEq h

def invert (tag : Proof Δ (tagged labels t j mark)) (moved : Proof Δ (related s i t j))
    (h : Proof Δ (member labels s i x)) : Proof Δ (edge .zero mark x) :=
  change (.conjLeft tag) (Inputs.value (.conjRight tag)) (moveEdge moved h)

def insertion (tag : Proof Δ (Travel.slot labels (timeAt s i) (Support.Check.Origin.label c xs))) :
    Proof Δ (member labels s i x) :=
  change (.refl _) (Inputs.value tag).symmEq (sealedEdge _ _ _ _)

def fromRoof (e : Proof Δ (.eq (flagAt s i) .one)) : Proof Δ (member labels s i x) :=
  change e.symmEq (.refl _) (roof _ _)

def copyMember (k : Term n) (e : Proof Δ (related s i t j)) (h : Proof Δ (member labels s i x)) :
    Proof Δ (member labels t j (.binary sendCode x k)) :=
  send k (moveEdge e h)

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
