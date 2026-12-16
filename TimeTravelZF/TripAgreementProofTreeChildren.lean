import TimeTravelZF.TripAgreementProofTreeRead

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

def split (ok : Proof Δ (valid N p s log y (tagTerm 9 d) x c)) :
    Proof Δ (.conj (.eq x (evidencePair (lhs x) (rhs x)))
      (.conj (valid N p s log y (fst d) (lhs x) (lhs c))
        (valid N p s log y (snd d) (rhs x) (rhs c)))) := by
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (read ok))) (headEq _ _)
  have eq := tailEq (Δ := Δ) (.numeral 9) d
  exact .conjIntro (.conjLeft h) (.conjIntro
    (relabel (.refl _) (mapOne .leftCode eq) (.refl _) (.conjLeft (.conjRight h)))
    (relabel (.refl _) (mapOne .rightCode eq) (.refl _) (.conjRight (.conjRight h))))

def object (ok : Proof Δ (valid N p s log y (tagTerm 10 f) x c)) :
    Proof Δ (.conj (.eq x (tagTerm 3 (pair (lhs x) (rhs x))))
      (.conj (agrees s (lhs x) (lhs x))
        (valid N p s log (Env.extended false y (lhs x)) f (rhs x) (lhs c)))) := by
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight (read ok)))) (headEq _ _)
  exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (relabel (.refl _) (tailEq _ _) (.refl _) (.conjRight (.conjRight h))))

def number (ok : Proof Δ (valid N p s log y (tagTerm 11 f) x c)) :
    Proof Δ (.conj (.eq x (tagTerm 4 (pair (lhs x) (rhs x))))
      (valid N p s log (Env.extended true y (lhs x)) f (rhs x) (lhs c))) := by
  have h := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight (read ok)))) (headEq _ _)
  exact .conjIntro (.conjLeft h) (relabel (.refl _) (tailEq _ _) (.refl _) (.conjRight h))

open Track.Batch (noteAt refAt images)
def denial (ok : Proof Δ (valid N p s log y (tagTerm 8 f) x c)) :
    let z := pointer c
    let t := noteAt z
    let r := refAt z
    Proof Δ (Track.caller N p s log (sourceF r) x t r (Annotation.frame t)
      (images z) f y (Env.obj y)) :=
  Track.Batch.decode (active ok) (.refl _) (.refl _)

def leaf (data : Proof Δ (row testAt (baseAt N p s log y (Env.obj y)) f x z))
    (other : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (valid N p s log y f x (node (header f x y z) .zero .zero)) :=
  make (.conjIntro data
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft other)) assumeEq)))
      (.conjIntro
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft (Proof.conjRight other))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjRight (Proof.conjRight other))) assumeEq))))))
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
