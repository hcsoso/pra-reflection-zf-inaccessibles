import TimeTravelZF.TripAgreementProofTreeObjectSlots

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

structure Frame (Δ : List (Formula n)) (σ τ : Nat → Nat) (r u v : Term n) where
  s : Term n
  d : Term n
  x : Term n
  y : Term n
  w : Term n
  before : ObjectWalk.Context Δ u r s d x y
  after : ObjectWalk.Context Δ v r s d x w
  left : Proof Δ (Internal.lower (fst u) r)
  right : Proof Δ (Internal.lower (fst v) r)
  slots : Slots Δ σ τ d y w

def initial (f s x : Term n) (h : Reads Δ σ τ y w) :
    Frame Δ σ τ f (world f s x y) (world f s x w) :=
  ⟨s,.zero,x,y,w,ObjectWalk.start _ _ _ _,ObjectWalk.start _ _ _ _,
    replaceBound (pairFields.left _ _).symmEq (.refl _) (withinSelf _),
    replaceBound (pairFields.left _ _).symmEq (.refl _) (withinSelf _), start h⟩

def Frame.bind (F : Frame Δ σ τ r u v) (lt : Proof Δ (Internal.lower r (.unary .succ a))) :
    Frame Δ (ZF.up σ) (ZF.up τ) (.unary .pred r) u v := by
  have live := positiveOf (extendBound lt (incBound (fitOfGap (zeroAdd a))))
  have e := Proof.impElim (zeroCases r) live
  have prev := withinPrev (replaceBound (.refl _) e (withinSelf r))
  exact ⟨F.s,.unary .succ F.d,F.x,F.y,F.w,
    ⟨F.before.state,(Rename.descendDepth F.left live).eqTrans (mapOne .succ F.before.level),
      F.before.left,F.before.right⟩,
    ⟨F.after.state,(Rename.descendDepth F.right live).eqTrans (mapOne .succ F.after.level),
      F.after.left,F.after.right⟩,
    extendBound F.left prev,extendBound F.right prev,deeper F.slots⟩

def Frame.move (F : Frame Δ σ τ r u v) (j : Nat)
    (h : Proof Δ (atSlot u r i (val (lit (σ j))))) :
    Proof Δ (atSlot v r i (val (lit (τ j)))) :=
  F.after.give (Occurrence.changeIndex (numeralEquation args _)
    ((F.slots j).move (Occurrence.changeIndex (numeralEquation args _).symmEq (F.before.take h))))

def Preserves (Δ : List (Formula n)) (σ τ : Nat → Nat) (g h : Term n) :=
  ∀ ⦃f r t q u v : Term n⦄, Frame Δ σ τ r u v → Proof Δ (Internal.lower r f) →
    Proof Δ (Internal.lower t g) → Proof Δ (Internal.lower q h) →
    Proof Δ (ObjectWalk.check f r g t u) → Proof Δ (ObjectWalk.check f r h q v)

open Track.Batch.Numerical (replace)

def quoted (eg : Proof Δ (.eq g a)) (eh : Proof Δ (.eq h b)) (child : Preserves Δ σ τ a b) :
    Preserves Δ σ τ g h := by
  intro f r t q u v F L R S old
  exact replace (.refl _) eh.symmEq (child F L (replaceBound (.refl _) eg R)
    (replaceBound (.refl _) eh S) (replace (.refl _) eg old))
end ObjectLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
