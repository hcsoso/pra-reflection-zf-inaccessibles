import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealMatch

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

namespace Seal.Match
open Support.Check.Origin (insMatrix label)

variable {tape bound e ps : Term n}

def recode (eq : Proof Δ (.eq f g)) (old : Proof Δ (ObjectWalk.compare g g s x y)) :
    Proof Δ (ObjectWalk.compare f g s x y) :=
  (mapTwo (paramCourse ObjectWalk.step) (mapTwo .pairCode (mapTwo .pairCode eq eq) (.refl _))
    (mapTwo .pairCode eq (.refl _))).eqTrans old

def compare (z : Term n) (board : Proof Δ (Color.Checked.state s))
    (guard : Proof Δ (check s tape bound x y e))
    (key : Proof Δ (Travel.slot (dots s) y (Support.point N y k .zero)))
    (fit : Proof Δ (Support.Check.Scope.oneArg y ps c))
    (data : Proof Δ (boundTo N u (member e) (pivot e) k c ps w f)) :
    let v := Support.point N (pivot e) k .zero
    let dst := result s (Support.point N y k .zero) (markDot s e) u v (pivot e) z
    Proof Δ (ObjectWalk.Joint.valid f (insMatrix c) dst (Env.obj w)
      (shift (push x (push y ps)) (width u))) := by
  have rest := Proof.conjRight data
  have args := Proof.conjRight (Proof.conjRight rest)
  have facts := Proof.conjRight args
  have proof₀ := onPaste z board key (Proof.conjLeft data) (Proof.conjLeft fit) (Proof.conjLeft args)
    (Proof.conjRight fit) (Proof.conjLeft (Proof.conjRight (Proof.conjRight guard)))
    (Proof.conjLeft rest) (Proof.conjLeft (Proof.conjRight rest))
  have frame := Proof.conjLeft (Proof.conjRight facts)
  have aligned := ObjectWalk.Reverse.flipValid
    (ObjectWalk.Reverse.resetRight frame (ObjectWalk.Reverse.flipValid proof₀))
  exact .conjIntro (recode (Proof.conjLeft facts) (.conjLeft aligned))
    (recode (Proof.conjLeft facts) (.conjRight aligned))

end Seal.Match
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
