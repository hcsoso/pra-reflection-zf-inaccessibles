import TimeTravelZF.TripAgreementTrackNumericAtoms

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Inputs.Archive.Links.Cert.Vault.Special.Support (clock)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check (header)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin
open Funding (required)
variable {log book vault shelf labels key : Term n}

open Exit Reindex Lowering Placement Funding Annotation
namespace Batch
variable {ctx xs ann refs ms tag : Term n}

namespace Numerical
open ObjectWalk
open Vault.Dynamic (reveal)
open Vault.Dynamic.Project (splitPair)
open Library.Encode Source.Quote

def underNeg {P Q : Program 2} (child : Preserves Δ (val P) (val Q)) :
    Preserves Δ (val (fixed 8 P)) (val (fixed 8 Q)) := by
  refine quoted (Library.Encode.tag 8 (ident P)) (Library.Encode.tag 8 (ident Q)) ?_
  intro f r t q u L R S old
  have eq := reveal (j := 7) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := readNeg left R (replace eq (.refl _) old)
  exact replace eq.symmEq (.refl _) (makeNeg left S (child
    (withinPrev (extendBound left (bodySmaller _ _)))
    (withinPrev (extendBound R (bodySmaller _ _)))
    (withinPrev (extendBound S (bodySmaller _ _))) inner))

def underObject {P Q : Program 2} (child : Preserves Δ (val P) (val Q)) :
    Preserves Δ (val (fixed 10 P)) (val (fixed 10 Q)) := by
  refine quoted (Library.Encode.tag 10 (ident P)) (Library.Encode.tag 10 (ident Q)) ?_
  intro f r t q u L R S old
  have eq := reveal (j := 9) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := readObject left R (replace eq (.refl _) old)
  exact replace eq.symmEq (.refl _) (makeObject left S (child
    (Birth.predLower (extendBound left (bodySmaller _ _)))
    (Birth.predLower (extendBound R (bodySmaller _ _)))
    (Birth.predLower (extendBound S (bodySmaller _ _))) inner))

def underNumber {P Q : Program 2} (child : Preserves Δ (val P) (val Q)) :
    Preserves Δ (val (fixed 11 P)) (val (fixed 11 Q)) := by
  refine quoted (Library.Encode.tag 11 (ident P)) (Library.Encode.tag 11 (ident Q)) ?_
  intro f r t q u L R S old
  have eq := reveal (j := 10) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := readNumber left R (replace eq (.refl _) old)
  exact replace eq.symmEq (.refl _) (makeNumber left S (child
    (withinPrev (extendBound left (bodySmaller _ _)))
    (withinPrev (extendBound R (bodySmaller _ _)))
    (withinPrev (extendBound S (bodySmaller _ _))) inner))

def underPair {P Q A B : Program 2} (l : Preserves Δ (val P) (val Q))
    (right : Preserves Δ (val A) (val B)) :
    Preserves Δ (val (fixed 9 (mk P A))) (val (fixed 9 (mk Q B))) := by
  refine quoted (Library.Encode.tag 9 (Library.Encode.join (ident P) (ident A)))
    (Library.Encode.tag 9 (Library.Encode.join (ident Q) (ident B))) ?_
  intro f r t q u L R S old
  have eq := splitPair (j := 8) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := readBoth left R (replace eq (.refl _) old)
  exact replace eq.symmEq (.refl _) (makeBoth left S
    (l (withinPrev (extendBound left (leftSmaller _ _ _)))
      (withinPrev (extendBound R (leftSmaller _ _ _)))
      (withinPrev (extendBound S (leftSmaller _ _ _))) (.conjLeft inner))
    (right (withinPrev (extendBound left (rightSmaller _ _ _)))
      (withinPrev (extendBound R (rightSmaller _ _ _)))
      (withinPrev (extendBound S (rightSmaller _ _ _))) (.conjRight inner)))

def substitution (A : F) (σ : Nat → Num) :
    Preserves Δ (val (form A)) (val (form (A.substN σ))) := by
  cases A <;> simp only [F.substN,form]
  case eq => exact unchanged 0 (by decide) _
  case mem => exact unchanged 1 (by decide) _
  case prec => exact unchanged 2 (by decide) _
  case roof => exact unchanged 3 (by decide) _
  case bank => exact unchanged 4 (by decide) _
  case row => exact rowAtom _ _ _
  case numEq => exact numericAtom 6 (by decide) (by decide) _ _
  case lt => exact numericAtom 7 (by decide) (by decide) _ _
  case neg A => exact underNeg (substitution A σ)
  case conj A B => exact underPair (substitution A σ) (substitution B σ)
  case ex A => exact underObject (substitution A σ)
  case exN A => exact underNumber (substitution A (Aux.under σ))
termination_by structural A

def bothTests (A : F) (σ : Nat → Num)
    (old : Proof Δ (Joint.valid f (val (form A)) s m q)) :
    Proof Δ (Joint.valid f (val (form (A.substN σ))) s m q) :=
  .conjIntro (substitution A σ (withinSelf _) (withinSelf _) (withinSelf _) (.conjLeft old))
    (substitution A σ (withinSelf _) (withinSelf _) (withinSelf _) (.conjRight old))

end Numerical
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
