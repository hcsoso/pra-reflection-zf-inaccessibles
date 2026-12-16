import TimeTravelZF.TripAgreementProofTreeDepthColorClosure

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
namespace Color
open Ledger (related)

def transport (h : Proof Δ (valid s g))
    (move : ∀ {P : Formula n} {i : Term n}, Proof (P :: Δ) (validAt (count s) i) →
      Proof (P :: Δ) (.conj (validAt (count t) i) (related s i t i))) :
    Proof Δ (valid t g) := by
  refine build ?_
  intro P i j hit
  have e := pairRead (PRA.under P h) hit
  have a := move (Proof.conjLeft e)
  have b := move (Proof.conjLeft (Proof.conjRight e))
  exact .conjIntro (.conjLeft a) (.conjIntro (.conjLeft b)
    (Ledger.transitive (Ledger.reverse (.conjRight a))
      (Ledger.transitive (.conjRight (.conjRight e)) (.conjRight b))))

def sameDots (e : Proof Δ (.eq (dots t) (dots s))) (h : Proof Δ (valid s g)) :
    Proof Δ (valid t g) := by
  refine transport h ?_
  intro P i lt
  have r := mapTwo getDefault (PRA.under P e.symmEq) (.refl i)
  exact .conjIntro (replaceBound (mapOne Lists.size (PRA.under _ e.symmEq)) (.refl _) lt)
    (.conjIntro (mapOne .leftCode r) (mapOne .leftCode (mapOne .rightCode r)))

def coherent (s : Term n) := valid s (graph s)

def transfer (e : Proof Δ (.eq (dots t) (dots s))) (f : Proof Δ (.eq (graph t) (graph s)))
    (h : Proof Δ (coherent s)) : Proof Δ (coherent t) :=
  change f (sameDots e h)

def move (e : Proof Δ (.eq t s)) (h : Proof Δ (coherent s)) : Proof Δ (coherent t) :=
  transfer (mapOne .leftCode (mapOne .rightCode e))
    (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e)))) h

def saturateAt (e : Proof Δ (.eq (graph s) (fst (sat d g a))))
    (len : Proof Δ (.eq (count s) d)) (h : Proof Δ (valid s g)) : Proof Δ (coherent s) :=
  change (e.eqTrans (mapOne .leftCode (mapThree Diagram.saturate len.symmEq (.refl _) (.refl _))))
    (saturate _ h)

def birth (N x : Term n) (h : Proof Δ (coherent s)) : Proof Δ (coherent (born N s x)) := by
  refine saturateAt ((Birth.graphEq _ _ _).eqTrans (mapOne .leftCode (Birth.updateEq _ _)))
    (countNext _ _ _) (transport h ?_)
  intro P i lt
  have src := Inputs.available lt
  exact .conjIntro (replaceBound (countNext _ _ _).symmEq (.refl _) (withinNext lt))
    (Ledger.coordinates src (Birth.oldSlot _ _ src) (.refl _) (.refl _))

def append (left : Proof Δ (valid s g)) (right : Proof Δ (valid s h)) :
    Proof Δ (valid s (cat g h)) := by
  refine build ?_
  intro P i j hit
  exact splitCat hit (pairRead (PRA.under _ (PRA.under P left)) assumeEq)
    (pairRead (PRA.under _ (PRA.under P right)) assumeEq)

end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
