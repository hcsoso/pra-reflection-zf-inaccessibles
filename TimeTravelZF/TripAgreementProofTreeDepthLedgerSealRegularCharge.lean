import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularBranches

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

def atomicCost (a b : Term n) :
    Proof Δ (.eq (Denials.rank (joinCode 1 a b)) .zero) := by
  have small : Proof Δ (Internal.lower (.numeral 7) .one) :=
    withinNext (withinNext (withinNext (withinNext (withinNext (withinNext (withinSelf .one))))))
  exact .conjRight (Signature.atom (replaceBound (.refl _) (headEq _ _).symmEq small))

def questionCost : Proof Δ (.eq (required question) .one) := by
  have e := (mapOne gradeCode (questionEq (Δ := Δ))).eqTrans (Denials.binderRank 0 matrix)
  have u := atomicCost (Δ := Δ) .zero .one
  have v := atomicCost (Δ := Δ) .zero (.numeral 2)
  have test := (mapTwo .sub v u).eqTrans (subZero _)
  exact mapOne .succ (e.eqTrans ((Denials.pairRank _ _).eqTrans
    ((mapThree .ifZero test u v).eqTrans (zeroBranch _ _))))

def paid (h : Proof Δ (Internal.lower N (.numeral 2))) :
    Proof Δ (Internal.lower N (required question)) :=
  replaceBound (.refl _) questionCost.symmEq (withinPrev h)

def ticketAt (p a y d m log ann refs : Term n)
    (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (cap : Proof Δ (Internal.lower N (.numeral 2))) :
    Mixed.Access Δ N p (offered N g s y) (register N g s a y d m log question depsCtx ann refs)
      question (saved s a y d m) (note N g s a y d m) (Links.ref (size log) question depsCtx ann refs) :=
  access p a y d m log depsCtx ann refs ok pos (paid cap)

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
