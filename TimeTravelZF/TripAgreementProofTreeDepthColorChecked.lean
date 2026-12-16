import TimeTravelZF.TripAgreementProofTreeDepthColorDiagonal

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
namespace Color
open Ledger (related)

namespace Checked

def outputDiag (N x k : Term n) (h : Proof Δ (diagonal s)) : Proof Δ (diagonal (output N s x k)) := by
  refine casesOf (P := .eq k .zero) (Q := .eq k (.unary .succ (.unary .pred k))) (zeroCases k) ?_ ?_
  · have e : Proof (.eq k .zero :: Δ) (.eq k .zero) := assumeEq
    have midEq : Proof (.eq k .zero :: Δ) (.eq (mid N s x k) (Birth.prepared N s x k)) :=
      (mapThree Draw.insertRun e (.refl _) (.refl _)).eqTrans (beginIns _ _ _ _)
    have out := (mapThree Draw.roofRun e midEq (.refl N)).eqTrans (loopZero _ _)
    exact move out (transfer (prepareDots _ _ _ _) (prepareSame _ _ _ _) (PRA.under _ h))
  · have e : Proof (.eq k (.unary .succ (.unary .pred k)) :: Δ)
        (.eq k (.unary .succ (.unary .pred k))) := assumeEq
    have out := (mapThree Draw.roofRun e (.refl (mid N s x k)) (.refl N)).eqTrans (loopNext _ _ _)
    exact move out (birth _ _ _)

def state (s : Term n) := Formula.conj (Boards.valid s) (diagonal s)
def start (N : Term n) : Proof Δ (state (Anchor.initial N)) :=
  .conjIntro (Boards.start _) (build (seedDiagonal _))

def draw (N x k : Term n) (h : Proof Δ (state s)) : Proof Δ (state (output N s x k)) :=
  .conjIntro (Boards.draw _ _ _ (.conjLeft h)) (outputDiag _ _ _ (.conjRight h))

def trip (guards : Travel.Guards Δ N s x z y t j a b c d u v w) (h : Proof Δ (state s)) :
    Proof Δ (state (result s a d u v j z)) :=
  .conjIntro (Boards.trip guards (.conjLeft h)) (build (tripDiagonal _ _ _ _ _ _ _))

def resume (ret : Travel.Return Δ N s y t j a d u v w) (h : Proof Δ (state s)) :
    Proof Δ (state (result s a d u v j t)) := trip ret.guards h

def coherentAt (h : Proof Δ (state s)) : Proof Δ (coherent s) := .conjLeft (.conjLeft (.conjLeft h))

def matchAt (h : Proof Δ (state s)) (eq : Proof Δ (agrees s i j)) : Proof Δ (related s i s j) :=
  agree (coherentAt h) eq

end Checked
end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
