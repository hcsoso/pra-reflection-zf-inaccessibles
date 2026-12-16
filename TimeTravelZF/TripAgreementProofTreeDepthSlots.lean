import TimeTravelZF.TripAgreementProofTreeDepthReturn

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

open ObjectWalk Occurrence
open Library.Encode Source.Quote

def edgeUp (h : Proof Δ (matchesAt s d x y i i)) :
    Proof Δ (matchesAt s (.unary .succ d) x y (.unary .succ i) (.unary .succ i)) := by
  refine .conjIntro (.impIntro (.refl _)) (.impIntro (.conjIntro assumeEq ?_))
  let P := Internal.lower (.unary .succ i) (.unary .succ d)
  have e := Proof.impElim (Proof.conjRight (PRA.under P h)) (replaceBound (predSucc _) (.refl _)
    (Birth.predLower (a := .unary .succ i) (b := d) assumeEq))
  exact Occurrence.transport (mapTwo getDefault (.refl _) (subBoth _ _).symmEq)
    (mapTwo getDefault (.refl _) (subBoth _ _).symmEq) (.conjRight e)

structure Slots (Δ : List (Formula n)) (r u : Term n) (o : Nat) where
  cap : Proof Δ (Internal.lower (fst u) r)
  read : ∀ j < o, Proof Δ (ObjectWalk.atSlot u r (.numeral j) (.numeral j))

def Slots.get {o : Nat} (H : Slots Δ r u o) (j : Nat) (lt : j < o) :
    Proof Δ (ObjectWalk.atSlot u r (val (lit j)) (val (lit j))) :=
  recast (numeralEquation args j) (numeralEquation args j) (H.read j lt)

def Slots.bind {o : Nat} (H : Slots Δ r u o) (lt : Proof Δ (Internal.lower r (.unary .succ a))) :
    Slots Δ (.unary .pred r) u (o+1) := by
  have live := positiveOf (extendBound lt (incBound (fitOfGap (zeroAdd a))))
  have e := Proof.impElim (zeroCases r) live
  have level := Rename.descendDepth H.cap live
  refine ⟨extendBound H.cap (withinPrev (replaceBound (.refl _) e (withinSelf r))), ?_⟩
  intro j hj
  refine changeContext (.refl _) level.symmEq (.refl _) (.refl _) ?_
  cases j with
  | zero =>
    exact .conjIntro (.impIntro (.refl _)) (.impIntro (.absurd
      (incompatible assumeEq (upperOf (zeroAdd _)))))
  | succ i => exact edgeUp (H.read i (Nat.lt_of_succ_lt_succ hj))

def beginSlots {o : Nat} (f s x : Term n)
    (self : ∀ i < o, Proof Δ (agrees s (Env.get x (.numeral i)) (Env.get x (.numeral i)))) :
    Slots Δ f (world f s x x) o :=
  ⟨replaceBound (pairFields.left _ _).symmEq (.refl _) (withinSelf _),
    fun i hi => (ObjectWalk.start s f x x).give (fromZero (self i hi))⟩
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
