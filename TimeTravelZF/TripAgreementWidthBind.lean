import TimeTravelZF.TripAgreementWidthCap2

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Capped
open ObjectWalk Occurrence Inputs

def closeSlot (old : Proof Δ (matchesAt s d (push a x) (push a x) i i)) :
    Proof Δ (matchesAt s (.unary .succ d) x x i i) := by
  refine .conjIntro (.impIntro (.refl _)) (.impIntro ?_)
  let P := Internal.lower i (.unary .succ d)
  have hi : Proof (P :: Δ) P := assumeEq
  have h := Proof.impElim (.conjRight (PRA.under P old)) (withinPrev hi)
  have e := (Occurrence.older a x hi).symmEq
  exact .conjIntro hi (Occurrence.transport e e (.conjRight h))

def closeRule (k s a x : Term n) :
    Rule (world k s (push a x) (push a x)) (world (.unary .succ k) s x x) (.eq .zero .zero) where
  slot := by
    intro Γ r i _ cap old
    have le := replaceBound (pairFields.left _ _) (.refl _) cap
    have e := Rename.descendDepth (incBound le) (.succNotZero r)
    have level := (mapOne .succ (subBoth k r).symmEq).eqTrans
      (e.symmEq.eqTrans (mapTwo .sub (.refl _) (predSucc r)))
    have h := closeSlot ((Joint.context k s (push a x) (push a x) r).take old)
    exact (Joint.context _ _ _ _ _).give (changeContext (.refl _) level (.refl _) (.refl _) h)

def closeAt (room : Proof Δ (Internal.lower k f))
    (old : Proof Δ (ObjectWalk.compare f f s (push a x) (push a x))) :
    Proof Δ (ObjectWalk.check f k f k (world (.unary .succ k) s x x)) := by
  let u := world k s (push a x) (push a x)
  let w := world (.unary .succ k) s x x
  have cap : Proof Δ (Internal.lower (fst u) k) :=
    replaceBound (pairFields.left _ _).symmEq (.refl _) (withinSelf _)
  have installed := Pass.install (u := u) ⟨room,cap⟩ room (ObjectWalk.start _ _ _ _) old
  have rule : Rule (rise u) (rise w) (Formula.eq (.zero : Term n) .zero).weaken := by
    simp only [u,w,Joint.riseWorld]
    simp only [push,rise,Term.rename_binary,Term.rename_unary,
      Formula.weaken,Formula.rename,Term.rename_zero]
    exact closeRule _ _ _ _
  exact earlier (.impElim (.impIntro (underHyp _ rule (.unary .succ (pair f k)))) (.refl _))
    (withinSelf _) room cap installed

def bind (old : Proof Δ (ObjectWalk.compare f f s (push a x) (push a x))) :
    Proof Δ (ObjectWalk.compare (tagTerm 10 f) (tagTerm 10 f) s x x) := by
  let B := tagTerm 10 f
  have lt := bodySmaller (Δ := Δ) (.numeral 10) f
  have eq := Proof.impElim (zeroCases B) (positiveOf (extendBound lt (incBound (fitOfGap (zeroAdd f)))))
  have child := closeAt (prevAllowance lt) old
  exact makeObject (withinSelf _) (withinSelf _)
    ((mapTwo (paramCourse ObjectWalk.step) (.refl _) (mapTwo .pairCode eq (.refl _))).eqTrans child)

open DiagonalRead (accepts onesNext)
def closeBinder (old : Proof Δ (accepts (.unary .succ d) f)) :
    Proof Δ (accepts d (tagTerm 10 f)) :=
  DiagonalRead.write (bind (Pass.bindings (onesNext d).symmEq (onesNext d).symmEq (DiagonalRead.read old)))

end Capped
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
