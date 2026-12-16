import TimeTravelZF.TripAgreementProofTreeObjectAtoms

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
namespace ObjectLift
open Library.Encode Source.Quote
open ObjectWalk Occurrence
variable {σ τ : Nat → Nat}
open Lowering
open Track.Batch.Numerical (replace)
open Cert.Vault.Dynamic (reveal)
open Cert.Vault.Dynamic.Project (splitPair)

def underNeg {P Q : Program 2} (child : Preserves Δ σ τ (val P) (val Q)) :
    Preserves Δ σ τ (val (fixed 8 P)) (val (fixed 8 Q)) := by
  refine quoted (Library.Encode.tag 8 (ident P)) (Library.Encode.tag 8 (ident Q)) ?_
  intro f r t q u v F L R S old
  have eq := reveal (j := 7) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := readNeg left R (replace eq (.refl _) old)
  exact replace eq.symmEq (.refl _) (makeNeg left S (child F
    (withinPrev (extendBound left (bodySmaller _ _)))
    (withinPrev (extendBound R (bodySmaller _ _)))
    (withinPrev (extendBound S (bodySmaller _ _))) inner))

def underObject {P Q : Program 2} (child : Preserves Δ (ZF.up σ) (ZF.up τ) (val P) (val Q)) :
    Preserves Δ σ τ (val (fixed 10 P)) (val (fixed 10 Q)) := by
  refine quoted (Library.Encode.tag 10 (ident P)) (Library.Encode.tag 10 (ident Q)) ?_
  intro f r t q u v F L R S old
  have eq := reveal (j := 9) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := readObject left R (replace eq (.refl _) old)
  exact replace eq.symmEq (.refl _) (makeObject left S (child (F.bind (extendBound left (bodySmaller _ _)))
    (Birth.predLower (extendBound left (bodySmaller _ _)))
    (Birth.predLower (extendBound R (bodySmaller _ _)))
    (Birth.predLower (extendBound S (bodySmaller _ _))) inner))

def underNumber {P Q : Program 2} (child : Preserves Δ σ τ (val P) (val Q)) :
    Preserves Δ σ τ (val (fixed 11 P)) (val (fixed 11 Q)) := by
  refine quoted (Library.Encode.tag 11 (ident P)) (Library.Encode.tag 11 (ident Q)) ?_
  intro f r t q u v F L R S old
  have eq := reveal (j := 10) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := readNumber left R (replace eq (.refl _) old)
  exact replace eq.symmEq (.refl _) (makeNumber left S (child F
    (withinPrev (extendBound left (bodySmaller _ _)))
    (withinPrev (extendBound R (bodySmaller _ _)))
    (withinPrev (extendBound S (bodySmaller _ _))) inner))

def underPair {P Q A B : Program 2} (l : Preserves Δ σ τ (val P) (val Q))
    (right : Preserves Δ σ τ (val A) (val B)) :
    Preserves Δ σ τ (val (fixed 9 (mk P A))) (val (fixed 9 (mk Q B))) := by
  refine quoted (Library.Encode.tag 9 (Library.Encode.join (ident P) (ident A)))
    (Library.Encode.tag 9 (Library.Encode.join (ident Q) (ident B))) ?_
  intro f r t q u v F L R S old
  have eq := splitPair (j := 8) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := readBoth left R (replace eq (.refl _) old)
  exact replace eq.symmEq (.refl _) (makeBoth left S
    (l F (withinPrev (extendBound left (leftSmaller _ _ _)))
      (withinPrev (extendBound R (leftSmaller _ _ _)))
      (withinPrev (extendBound S (leftSmaller _ _ _))) (.conjLeft inner))
    (right F (withinPrev (extendBound left (rightSmaller _ _ _)))
      (withinPrev (extendBound R (rightSmaller _ _ _)))
      (withinPrev (extendBound S (rightSmaller _ _ _))) (.conjRight inner)))


def renameProof (A : F) (σ τ : Nat → Nat) :
    Preserves Δ σ τ (val (form (A.rename σ))) (val (form (A.rename τ))) := by
  cases A <;> simp only [F.rename,form]
  case eq => exact twoSlots 0 (by decide) _ _
  case mem => exact twoSlots 1 (by decide) _ _
  case prec => exact twoSlots 2 (by decide) _ _
  case roof => exact oneSlot 3 (by decide) (by decide) _
  case bank => exact oneSlot 4 (by decide) (by decide) _
  case row => exact rowSlot _ _
  case numEq => exact noSlots 6 (by decide) (by decide) _
  case lt => exact noSlots 7 (by decide) (by decide) _
  case neg A => exact underNeg (renameProof A σ τ)
  case conj A B => exact underPair (renameProof A σ τ) (renameProof B σ τ)
  case ex A => exact underObject (renameProof A (ZF.up σ) (ZF.up τ))
  case exN A => exact underNumber (renameProof A σ τ)
termination_by structural A
end ObjectLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
