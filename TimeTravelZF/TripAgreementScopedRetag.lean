import TimeTravelZF.TripAgreementScopedCollection

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Scoped
open Rename.Embed (embedded)
variable {E : Formula n}
def guarded (j : Nat) (f : Term n) :=
  tagTerm 10 (targetJoin (joinCode j .zero .one) f)

def beneath (l s x y : Term n) :
    Context Δ (world (tagTerm 10 l) s x y) (.unary .pred (tagTerm 10 l)) s .one x y := by
  have D := Rename.initial (Δ := Δ) (tagTerm 10 l) (pair s (pair x y))
  exact (start _ _ _ _).bind D.cap (nodeLive _ _)

/-- The order test reads the same two slots as membership. Changing
its tag changes the parent code, so reset the allowances on the other
subtree and preserve the shared binder depth. -/
def retag (h : Proof Δ (ObjectWalk.compare (guarded 1 f) (guarded 1 f) s x y)) :
    Proof Δ (ObjectWalk.compare (guarded 2 f) (guarded 2 f) s x y) := by
  let A := targetJoin (joinCode 1 .zero .one) f
  let B := targetJoin (joinCode 2 .zero .one) f
  have C := beneath (Δ := Δ) A s x y
  have D := beneath (Δ := Δ) B s x y
  have L := (Rename.initial (Δ := Δ) (tagTerm 10 A) (pair s (pair x y))).bind (bodySmaller _ _)
  have R := (Rename.initial (Δ := Δ) (tagTerm 10 B) (pair s (pair x y))).bind (bodySmaller _ _)
  have kids := readBoth L.fits L.fits (readObject (withinSelf _) (withinSelf _) h)
  have slots := readPair 1 (by decide) (Proof.conjLeft kids)
  have path : Pass.Path Δ false (world (guarded 1 f) s x y) (.unary .pred (guarded 1 f))
      (world (guarded 2 f) s x y) (.unary .pred (guarded 2 f)) .zero .zero :=
    ⟨.conjIntro (C.state.eqTrans D.state.symmEq)
      (.conjIntro (C.left.eqTrans D.left.symmEq)
        (.conjIntro (C.right.eqTrans D.right.symmEq) (.refl .zero))),C.level.eqTrans D.level.symmEq⟩
  have l := L.below (rightSmaller (.numeral 9) (joinCode 1 .zero .one) f)
  have r := R.below (rightSmaller (.numeral 9) (joinCode 2 .zero .one) f)
  exact makeObject (withinSelf _) (withinSelf _) (makeBoth R.fits R.fits
    (makePair 2 (by decide) _ (D.give (C.take (.conjLeft slots))) (D.give (C.take (.conjRight slots))))
    (Pass.transfer l l.fits r r.fits path (.conjRight kids)))

def changeOrder (h : Proof Δ (Joint.valid (guarded 1 f) (guarded 1 f) s x y)) :
    Proof Δ (Joint.valid (guarded 2 f) (guarded 2 f) s x y) :=
  .conjIntro (retag (.conjLeft h)) (retag (.conjRight h))
end Scoped
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
