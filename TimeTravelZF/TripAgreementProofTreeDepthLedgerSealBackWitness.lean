import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackRight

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

open Annotation (origin)
open Minimum.Build (drawingOK)

def evidenceAt (labels tape N p s log w f x c : Term n) :=
  Formula.conj (Minimum.checked labels N p s log w f x c) (drawingOK labels tape s c)

def childrenAt (labels tape N p s log w a h x out : Term n) :=
  let v := Env.extended false w (lhs x)
  Formula.conj (evidenceAt labels tape N p s log v a (lhs (rhs x)) (lhs (lhs out)))
    (evidenceAt labels tape N p s log v h (lhs (rhs (rhs x))) (lhs (rhs (lhs out))))

def children (old : Proof Δ (Store.returned N p s log stack trees (Mixed.frameFor t) t r arg out))
    (full : Proof Δ (Full.completeAt labels tape N p s log stack trees t r arg out))
    (e : Proof Δ (.eq (sourceF r) (tagTerm 10 (targetJoin a (targetJoin h d))))) :
    Proof Δ (childrenAt labels tape N p (Mixed.boardFor s t) log (Context.owner out)
      a h (Cert.sent (origin t) arg) out) := by
  have prior := Proof.conjLeft full
  have root := Proof.conjRight (SetLog.incoming old (Proof.conjLeft prior) e)
  have tree := Proof.conjLeft (Proof.conjLeft root)
  have sealedAt := LeftPlan.headTree (Proof.conjLeft (Proof.conjRight prior))
  have geo := (Geometry.testEq _ _ _ _ _).symmEq.eqTrans
    (Minimum.Reply.front (Geometry.State.active (Proof.conjRight (Proof.conjRight (Proof.conjRight full)))))
  have body := Proof.conjRight (Proof.conjRight (SetLog.unpack root))
  have pairTree := Proof.conjLeft (Proof.conjLeft body)
  have ss := Tree.split pairTree (Tree.unpackObject tree sealedAt)
  have gs := Geometry.split pairTree (Geometry.unpackObject tree geo)
  have two := Proof.conjRight (SetLog.separate body)
  have edge := Proof.conjLeft two
  have rest := Proof.conjRight two
  have tailTree := Proof.conjLeft (Proof.conjLeft rest)
  have yesProof := Proof.conjLeft (Proof.conjRight (SetLog.separate rest))
  have ss' := Tree.split tailTree (Proof.conjRight ss)
  have gs' := Geometry.split tailTree (Proof.conjRight gs)
  exact .conjIntro
    (.conjIntro (.conjLeft edge) (.conjIntro (.conjRight edge) (.conjIntro (.conjLeft ss) (.conjLeft gs))))
    (.conjIntro (.conjLeft yesProof) (.conjIntro (.conjRight yesProof)
      (.conjIntro (.conjLeft ss') (.conjLeft gs'))))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
