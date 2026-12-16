import TimeTravelZF.TripAgreementProofTreeDepthChains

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

namespace Bank

/-- The second bank entry is the particular roof over the first.
Keeping its index makes the witness available after any number of trips. -/
def above (s i j : Term n) := Formula.conj (boundedEdge s i j)
  (.conj (Travel.slot (dots s) j (Anchor.point s j)) (.eq (fst (Anchor.point s j)) .one))

def certify (edge : Proof Δ (boundedEdge s i j)) (hit : Proof Δ (Travel.slot (dots s) j x))
    (flag : Proof Δ (.eq (fst x) .one)) : Proof Δ (above s i j) := by
  have e := (mapOne .pred hit).eqTrans (predSucc _)
  exact .conjIntro edge (.conjIntro (hit.eqTrans (mapOne .succ e.symmEq))
    ((mapOne .leftCode e).eqTrans flag))

def authorize (ok : Proof Δ (above s i j))
    (room : Proof Δ (Internal.lower (amount s) (.unary .succ .one))) :
    DrawReady Δ s i := by
  have edge := Proof.conjLeft ok
  have top := Proof.conjRight ok
  exact ⟨.conjLeft edge,inhabited (ceiling (.conjLeft top) (.conjRight top)
    (.conjRight (.conjRight edge))),positiveOf (withinPrev room),
    .impIntro (.absurd (.impElim (PRA.under _ (notLast room)) assumeEq))⟩

def draw (N x k : Term n) (ok : Proof Δ (above s i j)) :
    Proof Δ (above (output N s x k) i j) :=
  certify (Birth.stable N x k (.conjLeft ok)) (outputSlot N x k (.conjLeft (.conjRight ok)))
    (.conjRight (.conjRight ok))

def carry (a d u v k z : Term n) (ok : Proof Δ (above s i j)) :
    Proof Δ (above (result s a d u v k z) (plus (width u) i) (plus (width u) j)) :=
  certify (shiftedEdge a d u v k z (.conjLeft ok))
    (Travel.oldSlot a d u v k z (.conjLeft (.conjRight ok)))
    ((carried _ _ _).flag.eqTrans (.conjRight (.conjRight ok)))

def restore (t a d v k z : Term n) (ok : Proof Δ (above s i j)) :
    Proof Δ (above (result t a d (snd s) v k z) i j) := by
  have edge := Proof.conjLeft ok
  have l := oldBound (u := snd s) t (Proof.conjLeft edge)
  have r := oldBound (u := snd s) t (Proof.conjLeft (Proof.conjRight edge))
  have oldEdge := Proof.conjRight (Proof.conjRight edge)
  have e := (countTrip (Δ := Δ) t a d (snd s) v k z).symmEq
  refine certify (.conjIntro (replaceBound e (.refl _) l)
    (.conjIntro (replaceBound e (.refl _) r)
      (pasteEdge a d v k l r (catLeft _ (catLeft _ oldEdge))))) ?_ (.conjRight (.conjRight ok))
  exact (mapTwo Lists.lookup (resultDots _ _ _ _ _ _ _) (.refl _)).eqTrans
    (Birth.old _ (.conjLeft (.conjRight ok)))

def move (e : Proof Δ (.eq s t)) (l : Proof Δ (.eq a i)) (r : Proof Δ (.eq b j))
    (ok : Proof Δ (above t i j)) : Proof Δ (above s a b) := by
  have edge := moveEdge e (Proof.conjLeft ok)
  have top := Proof.conjRight ok
  have ds := mapOne .leftCode (mapOne .rightCode e)
  exact certify (.conjIntro (replaceBound (.refl _) (mapOne .succ l.symmEq) (.conjLeft edge))
    (.conjIntro (replaceBound (.refl _) (mapOne .succ r.symmEq) (.conjLeft (.conjRight edge)))
      ((mapTwo Lists.member (.refl _) (mapTwo .pairCode l r)).eqTrans (.conjRight (.conjRight edge)))))
    ((mapTwo Lists.lookup ds r).eqTrans (.conjLeft top)) (.conjRight top)
end Bank
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
