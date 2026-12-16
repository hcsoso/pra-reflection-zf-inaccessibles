import TimeTravelZF.TripAgreementProofTreeDepthDeepEarlier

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
namespace Deep
open Cert.Vault.Correspondence (agreement)
variable {dst : Term n}

namespace CompareTrees
open Context (owner)
open Move (proofAt)
variable {send : Bool}

def leftEq (e : Proof Δ (.eq x y)) : Proof Δ (.eq (lhs x) (lhs y)) :=
  mapOne .leftCode (mapOne .rightCode (mapOne .pred e))
def rightEq (e : Proof Δ (.eq x y)) : Proof Δ (.eq (rhs x) (rhs y)) :=
  mapOne .rightCode (mapOne .rightCode (mapOne .pred e))

def pairImage (eq : Proof Δ (.eq z (image send k x)))
    (shape : Proof Δ (.eq x (evidencePair (lhs x) (rhs x)))) :
    Proof Δ (.conj (.eq (lhs z) (image send k (lhs x))) (.eq (rhs z) (image send k (rhs x)))) := by
  cases send
  · exact .conjIntro (leftEq eq) (rightEq eq)
  · have e := eq.eqTrans ((mapTwo sendCode shape (.refl (.unary .succ k))).eqTrans (sendPair _ _ _))
    exact .conjIntro ((leftEq e).eqTrans (leftField 2 _ _)) ((rightEq e).eqTrans (rightField 2 _ _))

def objectImage (eq : Proof Δ (.eq z (image send k x)))
    (shape : Proof Δ (.eq x (tagTerm 3 (pair (lhs x) (rhs x))))) :
    Proof Δ (.eq (rhs z) (image send k (rhs x))) := by
  cases send
  · exact rightEq eq
  · have e := eq.eqTrans ((mapTwo sendCode shape (.refl (.unary .succ k))).eqTrans (Multi.sendObj _ _ _))
    exact (rightEq e).eqTrans (rightField 3 _ _)

def numberImage (eq : Proof Δ (.eq z (image send k x)))
    (shape : Proof Δ (.eq x (tagTerm 4 (pair (lhs x) (rhs x))))) :
    Proof Δ (.conj (.eq (lhs z) (lhs x)) (.eq (rhs z) (image send k (rhs x)))) := by
  cases send
  · exact .conjIntro (leftEq eq) (rightEq eq)
  · have e := eq.eqTrans ((mapTwo sendCode shape (.refl (.unary .succ k))).eqTrans
      (Cert.Transport.sendNum _ _ _))
    exact .conjIntro ((leftEq e).eqTrans (leftField 4 _ _)) ((rightEq e).eqTrans (rightField 4 _ _))

def rootEntry (src : Proof Δ (valid N p s log y f x c))
    (same : Proof Δ (compatible f g)) (link : Proof Δ (agreement y w f g))
    (eq : Proof Δ (.eq z (image send k x))) (h : Proof Δ (Truth.entry y f x)) :
    Proof Δ (Truth.entry w g z) := by
  refine .conjIntro (Truth.change link (.conjLeft h)) (.impIntro ?_)
  let P := Formula.eq (hd g) (.numeral 11)
  have tg : Proof (P :: Δ) P := assumeEq
  have tag := (PRA.under P (Proof.conjLeft (Links.weak same))).eqTrans tg
  have kids := Proof.impElim (PRA.under P (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (ProofTree.read src))))) tag
  have e := numberImage (PRA.under P eq) (.conjLeft kids)
  exact Truth.moveBody (PRA.under P link) (Proof.conjLeft e).symmEq
    (.impElim (PRA.under P (.conjRight h)) tag)

end CompareTrees
end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
