import TimeTravelZF.TripAgreementProofTreePathIndex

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
namespace Path
open PairRange

open Lowering (tagP bodyP)

/-- Paths are stored last step first. Reconstruct the current request
from the root so that no bound on its changing frame is required. -/
def decodeStep (branch : Program 2) : Program 3 :=
  let p : Program 3 := .proj 0
  let prev := readTable.apply₃ p (.proj 1) (bodyP p)
  ifZero.apply₃ p (.proj 2) (branch.apply₂ (tagP p) prev)

def request (branch : Program 2) (p r : Term n) := Term.binary (paramCourse (decodeStep branch)) p r

def atRoot (branch : Program 2) (r : Term n) :
    Proof Δ (.eq (request branch .zero r) r) := by
  let ys := input .zero (.binary (paramTable (decodeStep branch)) .zero r) r
  refine (courseEquation (decodeStep branch) .zero r).eqTrans ?_
  unfold decodeStep
  exact takeZero _ _ _ ys (.equation (.proj 0 ys)) (.equation (.proj 2 ys))

def atChild (branch : Program 2) (i p r : Term n) :
    Proof Δ (.eq (request branch (push i p) r) (.binary branch i (request branch p r))) := by
  let step := decodeStep branch
  let ys := input (push i p) (.binary (paramTable step) (push i p) r) r
  have cur : Proof Δ (.eq (.app (.proj 0) ys) (push i p)) := .equation (.proj 0 ys)
  have back := (ternaryComp .readTable _ (.proj 1) _ ys cur (.equation (.proj 1 ys))
    ((moreEq cur).eqTrans (tailEq _ _))).eqTrans (paramRead step r (bodySmaller i p))
  refine (courseEquation (decodeStep branch) (push i p) r).eqTrans ?_
  unfold decodeStep
  exact takeSucc _ _ _ ys (cur.eqTrans (nodeEq _ _))
    (binaryComp branch _ _ ys ((firstEq cur).eqTrans (headEq _ _)) back)

def childAddr (i k : Term n) := pair (push i (fst k)) (.unary .pred (snd k))

variable {H : Term n}
def addressEq (i : Term n) (nz : Proof Δ (nonzeroTerm d)) (H p : Term n) :
    Proof Δ (.eq (childAddr i (addr H d p)) (addr H (.unary .pred d) (push i p))) := by
  have e := (mapTwo .add (Proof.refl (limit H)) (Proof.impElim (zeroCases d) nz)).eqTrans
    (addSucc _ _)
  exact mapTwo .pairCode (mapTwo .nodeCode (.refl i) (pairFields.left _ _))
    ((mapOne .pred ((pairFields.right _ _).eqTrans e)).eqTrans (predSucc _))

def childCode (bit : Program 3) : Program 3 :=
  pairCode.apply₂ (nodeCode.apply₂ bit (leftCode.apply₁ (.proj 0)))
    (pred.apply₁ (rightCode.apply₁ (.proj 0)))

def childEq (bit : Program 3) (k tab r : Term n)
    (e : Proof Δ (.eq (.app bit (input k tab r)) i)) :
    Proof Δ (.eq (.ternary (childCode bit) k tab r) (childAddr i k)) := by
  let ys := input k tab r
  have cur : Proof Δ (.eq (.app (.proj 0) ys) k) := .equation (.proj 0 ys)
  exact binaryComp .pairCode _ _ ys
    (binaryComp .nodeCode _ _ ys e (unaryComp .leftCode _ ys cur))
    (unaryComp .pred _ ys (unaryComp .rightCode _ ys cur))
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
