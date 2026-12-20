import TimeTravelZF.BoundaryTIProvenanceFrozenResolveBooks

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

namespace Dynamic
open TimeTravelZF.Inaccessible.Induction.Transfer.Specialize (formula)

def unchanged (j : Nat) (lt : j < 8) (P : Term n) :
    Preserves (n := n) Δ (tagTerm j P) (tagTerm j P) := by
  intro f r t q u L R S old
  have info := expose old
  exact ObjectWalk.leaf ((Proof.conjLeft info).eqTrans (headEq _ _)) (headEq _ _) lt
    (.conjLeft (.conjRight (.conjRight info)))

def numericAtom (j : Nat) (lo : 5 < j) (hi : j < 8) (P Q : Term n) :
    Preserves Δ (tagTerm j P) (tagTerm j Q) := by
  intro f r t q u L R S old
  have tagF := (Proof.conjLeft (expose old)).eqTrans (headEq (.numeral j) P)
  exact ObjectWalk.leaf tagF (headEq _ _) hi (noAtoms _ _ _ tagF lo)

def rowAtom (P Q B : Term n) :
    Preserves Δ (joinCode 5 P B) (joinCode 5 Q B) := by
  intro f r t q u L R S old
  have eq := splitPair (j := 4) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  exact replace eq.symmEq (.refl _) (makeRow _ _ _ (ObjectWalk.readRow (replace eq (.refl _) old)))

def underNeg {P Q : Term n} (child : Preserves Δ P Q) :
    Preserves Δ (tagTerm 8 P) (tagTerm 8 Q) := by
  intro f r t q u L R S old
  have eq := reveal (j := 7) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := readNeg left R (replace eq (.refl _) old)
  exact replace eq.symmEq (.refl _) (makeNeg left S (child
    (withinPrev (extendBound left (bodySmaller _ _)))
    (withinPrev (extendBound R (bodySmaller _ _)))
    (withinPrev (extendBound S (bodySmaller _ _))) inner))

def underObject {P Q : Term n} (child : Preserves Δ P Q) :
    Preserves Δ (tagTerm 10 P) (tagTerm 10 Q) := by
  intro f r t q u L R S old
  have eq := reveal (j := 9) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := readObject left R (replace eq (.refl _) old)
  exact replace eq.symmEq (.refl _) (makeObject left S (child
    (Birth.predLower (extendBound left (bodySmaller _ _)))
    (Birth.predLower (extendBound R (bodySmaller _ _)))
    (Birth.predLower (extendBound S (bodySmaller _ _))) inner))

def underNumber {P Q : Term n} (child : Preserves Δ P Q) :
    Preserves Δ (tagTerm 11 P) (tagTerm 11 Q) := by
  intro f r t q u L R S old
  have eq := reveal (j := 10) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := readNumber left R (replace eq (.refl _) old)
  exact replace eq.symmEq (.refl _) (makeNumber left S (child
    (withinPrev (extendBound left (bodySmaller _ _)))
    (withinPrev (extendBound R (bodySmaller _ _)))
    (withinPrev (extendBound S (bodySmaller _ _))) inner))

def underPair {P Q A B : Term n} (l : Preserves Δ P Q)
    (right : Preserves Δ A B) :
    Preserves Δ (joinCode 9 P A) (joinCode 9 Q B) := by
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


def transfer (xs ys : List (Term n)) (d e : Nat) (A : F) :
    Preserves Δ (formula xs d A) (formula ys e A) := by
  cases A
  case eq => exact unchanged 0 (by decide) _
  case mem => exact unchanged 1 (by decide) _
  case prec => exact unchanged 2 (by decide) _
  case roof => exact unchanged 3 (by decide) _
  case bank => exact unchanged 4 (by decide) _
  case row => exact rowAtom _ _ _
  case numEq => exact numericAtom 6 (by decide) (by decide) _ _
  case lt => exact numericAtom 7 (by decide) (by decide) _ _
  case neg A => exact underNeg (transfer xs ys d e A)
  case conj A B => exact underPair (transfer xs ys d e A) (transfer xs ys d e B)
  case ex A => exact underObject (transfer xs ys d e A)
  case exN A => exact underNumber (transfer xs ys (d+1) (e+1) A)
termination_by structural A

def tests (xs ys : List (Term n)) (d e : Nat) (A : F)
    (old : Proof Δ (Joint.valid f (formula xs d A) s m q)) :
    Proof Δ (Joint.valid f (formula ys e A) s m q) :=
  .conjIntro (transfer xs ys d e A (withinSelf _) (withinSelf _) (withinSelf _) (.conjLeft old))
    (transfer xs ys d e A (withinSelf _) (withinSelf _) (withinSelf _) (.conjRight old))

end Dynamic
end Numerical
end Batch
end Track
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal