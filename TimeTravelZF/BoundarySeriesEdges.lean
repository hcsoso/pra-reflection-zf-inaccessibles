import TimeTravelZF.BoundaryRoofSeries
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Series
variable {f e : Term n} {h l : Nat}


def extendRange (N p : Term n) (h : Nat)
    (inside : Proof Δ (Internal.lower (handle k N p b i h) (.unary .succ x))) :
    Proof Δ (Internal.lower (handle k N p b i (h+1)) (.unary .succ x)) :=
  replaceBound (next _ _ _ _ _ _).symmEq (.refl _) (withinNext inside)

def rangeAt (k : Nat) (N p b i : Term n) (lt : l < h) :
    Proof Δ (Internal.lower (handle k N p b i h) (.unary .succ (handle k N p b i l))) := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases eq : l = h
    · subst l
      exact fitOfGap ((addZero _).eqTrans (next k N p b i h).symmEq)
    exact extendRange N p h (ih (by omega))

def markedAt (k : Nat) (N p b i : Term n) (lt : l+1 < h) :
    Proof Δ (mem (companions (body k N p b i h))
      (pair (handle k N p b i l) (handle k N p b i (l+1)))) := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases eq : h = l+1
    · subst h
      have old : Proof Δ (.eq (level k (body k N p b i (l+1)) (handle k N p b i l)) i) :=
        bornLevel k N (logAt k N p b i l) (body k N p b i l) (flag l) i .one _
      have hit := companion N (logAt k N p b i (l+1))
        (.binary (Machine.upperEdges k) (body k N p b i (l+1)) i) (next k N p b i l) old
      exact (mapTwo Lists.member (.refl _) (mapTwo .pairCode (.refl _) (next k N p b i l))).eqTrans hit
    exact changeMem (marksAfter k N (logAt k N p b i h) (body k N p b i h) (flag h) i .one _)
      (catLeft _ (ih (by omega)))

def retained (N p : Term n) (i : Term n) (le : l ≤ h)
    (hx : Proof Δ (Internal.lower (handle k N p b i l) (.unary .succ x)))
    (hy : Proof Δ (Internal.lower (handle k N p b i l) (.unary .succ y)))
    (hit : Proof Δ (mem (down (body k N p b i l)) (pair x y))) :
    Proof Δ (mem (down (body k N p b i h)) (pair x y)) := by
  induction h with
  | zero =>
    have eq : l = 0 := by omega
    subst l
    exact hit
  | succ h ih =>
    by_cases eq : l = h+1
    · subst l
      exact hit
    have wide : Proof Δ (Internal.lower (handle k N p b i h) (handle k N p b i l)) := by
      by_cases eq : l = h
      · subst h
        exact withinSelf _
      exact withinPrev (rangeAt k N p b i (by omega))
    exact preserve N (logAt k N p b i h) (flag h) i .one _
      (extendBound wide hx) (extendBound wide hy) (ih (by omega))

def firstAbove (N p : Term n) (pos : 0 < h)
    (hx : Proof Δ (Internal.lower (width k b) (.unary .succ x)))
    (le : Proof Δ (Internal.lower i (level k b x))) :
    Proof Δ (mem (down (body k N p b i h)) (pair x (width k b))) :=
  retained (b := b) N p i (l := 1) pos
    (extendRange (b := b) (i := i) N p 0 hx)
    (rangeAt (l := 0) k N p b i (by decide)) (roofAbove N p .zero hx le)

def underBoundary (N p b : Term n) (lt : l < h) (hi : Proof Δ (slotBound k i)) :
    Proof Δ (mem (down (body k N p b i h)) (pair (handle k N p b i l) i)) :=
  retained N p i (l := l+1) lt (rangeAt k N p b i (by omega))
    (within _ hi) (newBelow N (logAt k N p b i l) (body k N p b i l) (flag l) .one _ hi (withinSelf _))

def adjacent (k : Nat) (N p b i : Term n) (lt : l+1 < h) :
    Proof Δ (mem (down (body k N p b i h)) (pair (handle k N p b i l) (handle k N p b i (l+1)))) := by
  have prev : Proof Δ (.eq (level k (body k N p b i (l+1)) (handle k N p b i l)) i) :=
    bornLevel k N (logAt k N p b i l) (body k N p b i l) (flag l) i .one _
  have le := replaceBound (.refl _) prev.symmEq (withinSelf i)
  exact retained N p i (l := l+2) lt (rangeAt k N p b i (by omega))
    (rangeAt k N p b i (by omega))
    (roofAbove N (logAt k N p b i (l+1)) .one (rangeAt k N p b i (by omega)) le)
end Series
end TimeTravelZF.Inaccessible.Deduction.Permanent
