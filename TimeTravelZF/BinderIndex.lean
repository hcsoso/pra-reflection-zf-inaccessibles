import TimeTravelZF.BinderFrames

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Rename

def underZero (s : Program 2) (x b : Term n) :
    Proof Δ (.eq (.ternary (underBinders s) x .zero b) (.binary s x b)) :=
  (freeSlot s b (fitOfGap (zeroAdd x))).eqTrans
    ((zeroAdd _).eqTrans (mapTwo s (subZero _) (.refl _)))

def boundZero (s : Program 2) (d b : Term n) :
    Proof Δ (.eq (.ternary (underBinders s) .zero (.unary .succ d) b) .zero) :=
  fixedSlot s b (upperOf (zeroAdd (.unary .succ d)))

def underSucc (s : Program 2) (x d b : Term n) :
    Proof Δ (.eq (.ternary (underBinders s) (.unary .succ x) (.unary .succ d) b)
      (.unary .succ (.ternary (underBinders s) x d b))) := by
  refine casesOf (P := Internal.lower x d) (Q := upper x d) (Internal.compare x d) ?_ ?_
  · have h : Proof (Internal.lower x d :: Δ) (Internal.lower x d) := assumeEq
    have e := mapTwo s (subBoth (Δ := Internal.lower x d :: Δ) x d) (.refl b)
    exact (freeSlot s b (incBound h)).eqTrans ((mapTwo .add (.refl _) e).eqTrans
      ((succAdd _ _).eqTrans (mapOne .succ (freeSlot s b h).symmEq)))
  · have h : Proof (upper x d :: Δ) (upper x d) := assumeEq
    exact (fixedSlot s b (toUpper (incBound (PairRange.strictBound h)))).eqTrans
      (mapOne .succ (fixedSlot s b h).symmEq)

def slotLeft (x y : Term n) :
    Proof Δ (.eq (.binary Source.substitutePair .zero (key x y)) x) := by
  let xs : Fin 2 → Term n := Fin.cases .zero (Fin.cases (key x y) Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 1) xs) (key x y)) := .equation (.proj 1 xs)
  unfold Source.substitutePair
  exact takeZero (.proj 0) _ _ xs (.equation (.proj 0 xs))
    ((unaryComp .leftCode _ xs p).eqTrans (pairFields.left x y))

def slotRight (x y : Term n) :
    Proof Δ (.eq (.binary Source.substitutePair .one (key x y)) y) := by
  let xs : Fin 2 → Term n := Fin.cases .one (Fin.cases (key x y) Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 1) xs) (key x y)) := .equation (.proj 1 xs)
  have i : Proof Δ (.eq (.app (.proj 0) xs) .one) := .equation (.proj 0 xs)
  unfold Source.substitutePair
  exact takeSucc (.proj 0) _ _ xs (i := .zero) i (takeLt 1 _ i
    ((unaryComp .rightCode _ xs p).eqTrans (pairFields.right x y)))

def descendDepth {r B : Term n} (fit : Proof Δ (Internal.lower B r))
    (live : Proof Δ (Script.Scan.nonzeroTerm r)) :
    Proof Δ (.eq (.binary .sub B (.unary .pred r)) (.unary .succ (.binary .sub B r))) := by
  have e := Proof.impElim (zeroCases r) live
  have expand := fit.symmEq.eqTrans ((mapTwo .add e (.refl _)).eqTrans
    ((succAdd _ _).eqTrans (addSucc _ _).symmEq))
  exact (mapTwo .sub expand (.refl _)).eqTrans (cancelFirst _ _)

structure Room (Δ : List (Formula n)) (a r k : Term n) where
  fits : Proof Δ (Internal.lower r a)
  cap : Proof Δ (Internal.lower (.unary .leftCode k) r)

namespace Room
variable {a r k b : Term n} (h : Room Δ a r k)
include h

def below (lt : Proof Δ (Internal.lower a (.unary .succ b))) : Room Δ b r k :=
  ⟨extendBound h.fits (withinPrev lt),h.cap⟩

def bind (lt : Proof Δ (Internal.lower a (.unary .succ b))) :
    Room Δ b (.unary .pred r) k :=
  by
    have live := positiveOf (extendBound (extendBound h.fits lt) (incBound (fitOfGap (zeroAdd b))))
    have e := Proof.impElim (zeroCases r) live
    exact ⟨prevAllowance (extendBound h.fits lt),
      extendBound h.cap (withinPrev (replaceBound (.refl _) e (withinSelf r)))⟩

def deeper (lt : Proof Δ (Internal.lower a (.unary .succ b))) :
    Proof Δ (.eq (depth k (.unary .pred r)) (.unary .succ (depth k r))) := by
  have live := positiveOf (extendBound (extendBound h.fits lt) (incBound (fitOfGap (zeroAdd b))))
  exact descendDepth h.cap live

def change {x : Term n} (e : Proof Δ (.eq a x)) : Room Δ x r k :=
  ⟨replaceBound (.refl _) e h.fits,h.cap⟩

end Room

def initial (a b : Term n) : Room Δ a a (key a b) :=
  ⟨withinSelf _,replaceBound (pairFields.left _ _).symmEq (.refl _) (withinSelf _)⟩

end TreeScan.Rename
end TimeTravelZF.Aux.Replay.Numeric.Internal
