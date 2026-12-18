import TimeTravelZF.BoundaryTableResume
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree.Parametric
open Lowering
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt)
open Annotation (consEq)
variable {log : Term n}


variable {op : Program 2}

def split (ok : Proof Δ (valid op N p s log y (tagTerm 9 d) x c)) :
    Proof Δ (.conj (.eq x (evidencePair (lhs x) (rhs x)))
      (.conj (valid op N p s log y (fst d) (lhs x) (lhs c))
        (valid op N p s log y (snd d) (rhs x) (rhs c)))) := by
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (read ok))) (headEq _ _)
  have eq := tailEq (Δ := Δ) (.numeral 9) d
  exact .conjIntro (.conjLeft h) (.conjIntro
    (relabel (.refl _) (mapOne .leftCode eq) (.refl _) (.conjLeft (.conjRight h)))
    (relabel (.refl _) (mapOne .rightCode eq) (.refl _) (.conjRight (.conjRight h))))

def object (ok : Proof Δ (valid op N p s log y (tagTerm 10 f) x c)) :
    Proof Δ (.conj (.eq x (tagTerm 3 (pair (lhs x) (rhs x))))
      (.conj (agrees s (lhs x) (lhs x))
        (valid op N p s log (Env.extended false y (lhs x)) f (rhs x) (lhs c)))) := by
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight (read ok)))) (headEq _ _)
  exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (relabel (.refl _) (tailEq _ _) (.refl _) (.conjRight (.conjRight h))))

def number (ok : Proof Δ (valid op N p s log y (tagTerm 11 f) x c)) :
    Proof Δ (.conj (.eq x (tagTerm 4 (pair (lhs x) (rhs x))))
      (valid op N p s log (Env.extended true y (lhs x)) f (rhs x) (lhs c))) := by
  have h := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight (read ok)))) (headEq _ _)
  exact .conjIntro (.conjLeft h) (relabel (.refl _) (tailEq _ _) (.refl _) (.conjRight h))


end ProofTree.Parametric
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
