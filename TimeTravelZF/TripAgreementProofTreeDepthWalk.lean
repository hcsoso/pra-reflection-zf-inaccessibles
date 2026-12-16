import TimeTravelZF.TripAgreementProofTreeDepthSlots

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

open ObjectWalk
open Library.Encode Source.Quote

def walk {o : Nat} {r : Term n} (H : Slots Δ r u o) (A : F) (fits : A.obj ≤ o)
    (room : Proof Δ (Internal.lower r (val (form A)))) :
    Proof Δ (ObjectWalk.check (val (form A)) r (val (form A)) r u) := by
  cases A <;> simp only [F.obj] at fits
  case eq a b =>
    exact Scoped.recode (Library.Encode.tag 0 (Library.Encode.join (ident _) (ident _)))
      (makePair 0 (by decide) r (H.get a (by omega)) (H.get b (by omega)))
  case mem a b =>
    exact Scoped.recode (Library.Encode.tag 1 (Library.Encode.join (ident _) (ident _)))
      (makePair 1 (by decide) r (H.get a (by omega)) (H.get b (by omega)))
  case prec a b =>
    exact Scoped.recode (Library.Encode.tag 2 (Library.Encode.join (ident _) (ident _)))
      (makePair 2 (by decide) r (H.get a (by omega)) (H.get b (by omega)))
  case roof a =>
    exact Scoped.recode (Library.Encode.tag 3 (ident _))
      (makeSingle 3 (by decide) (by decide) r (H.get a fits))
  case bank a =>
    exact Scoped.recode (Library.Encode.tag 4 (ident _))
      (makeSingle 4 (by decide) (by decide) r (H.get a fits))
  case row e a =>
    exact Scoped.recode (Library.Encode.tag 5 (Library.Encode.join (ident _) (ident _)))
      (makeRow _ _ r (H.get a fits))
  case numEq =>
    exact Scoped.recode (Library.Encode.tag 6 (ident _)) (makeNumberAtom 6 (by decide) (by decide) _ _ _ _ _)
  case lt =>
    exact Scoped.recode (Library.Encode.tag 7 (ident _)) (makeNumberAtom 7 (by decide) (by decide) _ _ _ _ _)
  case neg A =>
    have e := Library.Encode.tag 8 (ident (Δ := Δ) (form A))
    have L := replaceBound (.refl _) e room
    exact Scoped.recode e (makeNeg L L (walk H A fits (withinPrev (extendBound L (bodySmaller _ _)))))
  case conj A B =>
    have e := NumericLift.pairEq (Δ := Δ) A B
    have L := replaceBound (.refl _) e room
    exact Scoped.recode e (makeBoth L L
      (walk H A (by omega) (withinPrev (extendBound L (leftSmaller _ _ _))))
      (walk H B (by omega) (withinPrev (extendBound L (rightSmaller _ _ _)))))
  case ex A =>
    have e := Library.Encode.tag 10 (ident (Δ := Δ) (form A))
    have L := replaceBound (.refl _) e room
    have lt := extendBound L (bodySmaller _ _)
    exact Scoped.recode e (makeObject L L (walk (H.bind lt) A (by omega) (Birth.predLower lt)))
  case exN A =>
    have e := Library.Encode.tag 11 (ident (Δ := Δ) (form A))
    have L := replaceBound (.refl _) e room
    exact Scoped.recode e (makeNumber L L (walk H A fits (withinPrev (extendBound L (bodySmaller _ _)))))
termination_by structural A

def reflexive {o : Nat} (A : F) (fits : A.obj ≤ o)
    (bound : Proof Δ (Internal.lower (size x) (.numeral o))) (live : Proof Δ (Rows.done s x x x)) :
    Proof Δ (Joint.valid (val (form A)) (val (form A)) s x x) := by
  have pos (j : Nat) (lt : j < o) : Proof Δ (inRange x (.numeral j)) :=
    extendBound bound (Raise.numeralLe (j+1) o lt)
  refine .conjIntro (walk (beginSlots _ s x (fun i hi => Rows.recovered live (pos i hi)))
    A fits (withinSelf _)) (walk (beginSlots _ Joint.probe (Joint.mask x) ?_) A fits (withinSelf _))
  intro j hj
  have e := (Joint.marked (pos j hj)).symmEq
  exact Occurrence.transport e e Joint.probeOne
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
