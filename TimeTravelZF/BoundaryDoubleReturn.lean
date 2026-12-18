import TimeTravelZF.BoundaryRestoredPage
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

def firstTape (k : Nat) (s x z t j : Term n) := addMove k s .travel (addr x z t j)

def firstStep (prev : Proof Δ (.eq (resultAt k N s) (.unary .succ (pair p b))))
    (guard : Return.Guards Δ k N p b x z t j a d u v w)
    (budget : Proof Δ (.eq (controls u) (pair (.unary .succ c) r))) :
    Proof Δ (.eq (resultAt k N (firstTape k s x z t j))
      (.unary .succ (pair p (restored k u b (fields a d v j z) (.unary .succ c) r)))) :=
  (Return.extend prev guard).eqTrans (mapOne .succ
    (mapTwo .pairCode (.refl _) (restoreEq _ _ _ budget)))

def twoTrips (k : Nat) (N p s b u q c r l o f : Term n) :=
  Formula.conj (.eq (.binary (game k).legal N s) .one)
    (Return.outcome k N p (restored k u b q c r) s f l o)

/-- Once the first travel has selected the archived page, no further
travel guard is assumed. The archived mark and key supply it. -/
def double (prev : Proof Δ (.eq (resultAt k N s) (.unary .succ (pair p b))))
    (guard : Return.Guards Δ k N p b x z t j a d u v w)
    (budget : Proof Δ (.eq (controls u) (pair (.unary .succ c) r)))
    (paid : Proof Δ (nonzeroTerm N))
    (hl : Proof Δ (inBoard k u l))
    (key : Proof Δ (Return.ordinary k u l f))
    (full : Proof Δ (.eq (Return.credit f) N))
    (mark : Proof Δ (mem (companions u) (pair l o))) :
    Proof Δ (twoTrips k N p (firstTape k s x z t j) b u (fields a d v j z) c r l o f) := by
  have step := firstStep prev guard budget
  exact .conjIntro (legal step) (Return.freshReturn step paid
    (keepBound _ _ _ _ hl) (keepDot _ _ _ _ key) full (keepMark _ _ _ _ _ mark))

def page (k : Nat) (N h g m f c r i : Term n) :=
  Series.body k N h (chargedBody g m f (.unary .succ c) r) i 3

def consecutive (k : Nat) (N p s b q h g m f c r i : Term n) :=
  let base := chargedBody g m f (.unary .succ c) r
  twoTrips k N p s b (page k N h g m f c r i) q c r
    (Series.handle k N h base i 0) (Series.handle k N h base i 1)
    (Series.saved k N h base i 0)

/-- The page saved just before the fourth roof already contains the
first pair, with the first roof's original full credit. -/
def fromThird (prev : Proof Δ (.eq (resultAt k N s) (.unary .succ (pair p b))))
    (guard : Return.Guards Δ k N p b x z t j a d (page k N h g m f c r i) v w)
    (paid : Proof Δ (nonzeroTerm N)) :
    Proof Δ (consecutive k N p (firstTape k s x z t j) b (fields a d v j z) h g m f c r i) := by
  let base := chargedBody g m f (.unary .succ c) r
  exact double prev guard (batchPaid k N h g m f (.unary .succ c) r i 3) paid
    (Series.rangeAt (l := 0) (h := 3) k N h base i (by decide))
    (Series.ordinaryAt (l := 0) (h := 3) k N h base i (by decide))
    (Return.creditEq _ _ _ _ _)
    (Series.markedAt (l := 0) (h := 3) k N h base i (by decide))

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
