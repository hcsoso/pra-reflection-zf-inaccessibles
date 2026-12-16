import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumTicket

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

namespace Minimum
def grade (A : F) (paid : Proof Δ (Internal.lower N (Funding.required (goal A)))) :
    Proof Δ (Internal.lower N (Funding.required (question A))) := by
  have e := Encode.tag 9 (Encode.join (Encode.ident (Δ := Δ) (form A))
    (Encode.tag 8 (Encode.tag 11 (Encode.ident (form (lowerBody A))))))
  have root := replaceBound (.refl _) (Denials.binderRank 1 _) (withinPrev paid)
  exact Support.Check.Origin.openNeg (Support.Check.Origin.second
    (replaceBound (.refl _) (mapOne gradeCode e) root))

def note (N s d w i : Term n) :=
  let a := layer N s i
  let j := count a
  Annotation.encode j (.unary .succ j) j (fresh N a) (Birth.mark N a)
    (pageAt N s i) (fresh N a) .zero .zero (savedFrame i w) (stackAt d (count s) w i)

def indexRow (N s d w i log f ctx ann refs : Term n) :=
  Mixed.insert log f (originAt N s i) (fresh N (layer N s i)) .zero (savedFrame i w)
    (pageAt N s i) ctx (stackAt d (count s) w i) ann refs

def issueAt (p s d w : Term n) (le : Proof Δ (Internal.lower k (lengthTwo i)))
    (funds : Proof Δ (Internal.lower N (Funding.required f)))
    (diag : Diagonal Δ (loop N s k)) :
    Proof Δ (Mixed.ticket N p (loop N s k) f (recordAt d (count s) w i) (note N s d w i)) := by
  have pos := growLoop.widthEq i (loopZero (Δ := Δ) N s)
  have eq := mapTwo .nodeCode (Proof.refl (Δ := Δ) (.numeral 6))
    (mapTwo .pairCode pos (mapTwo .pairCode (mapOne .succ pos)
      (Proof.refl (pair (savedFrame i w) (stackAt d (count s) w i)))))
  exact Mixed.changePayload eq.symmEq
    (stackTicket _ _ _ _ (pageWidth _ _ _) (liveAt s le funds diag))

def accessAt (p s d w log ctx ann refs : Term n) (le : Proof Δ (Internal.lower k (lengthTwo i)))
    (funds : Proof Δ (Internal.lower N (Funding.required f)))
    (diag : Diagonal Δ (loop N s k)) :
    Mixed.Access Δ N p (loop N s k) (indexRow N s d w i log f ctx ann refs) f
      (recordAt d (count s) w i) (note N s d w i) (Links.ref (size log) f ctx ann refs) :=
  ⟨issueAt p s d w le funds diag,stackHit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

def drawn (A : F) (p s x d w log ctx ann refs : Term n)
    (lt : Proof Δ (Internal.lower (.unary .succ k) (.unary .succ i)))
    (paid : Proof Δ (Internal.lower N (Funding.required (goal A)))) :
    let b := mid N s x (lengthTwo k)
    Mixed.Access Δ N p (post N s x k) (indexRow N b d w i log (question A) ctx ann refs)
      (question A) (recordAt d (count b) w i) (note N b d w i)
      (Links.ref (size log) (question A) ctx ann refs) :=
  accessAt p _ d w log ctx ann refs (withinShift lt) (grade A paid) (drawDiagonal N s x _)
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
