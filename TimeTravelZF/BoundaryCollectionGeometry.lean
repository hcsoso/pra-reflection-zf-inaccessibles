import TimeTravelZF.BoundaryCopiedLevel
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

variable {e F : Term n}
def earlier (N h i : Term n) (hx : Proof Δ (inBoard k u x)) (n : Nat) :
    Proof Δ (inBoard k (Series.body k N h u i (n+1)) x) :=
  extendBound (Series.rangeAt (l := 0) (h := n+1) k N h u i (by omega)) (withinNext hx)

def beforeThird (N h i : Term n) (hx : Proof Δ (inBoard k u x)) :
    Proof Δ (slot (Return.history (Series.saved k N h u i 2)) x x) :=
  (mapTwo Lists.lookup (Return.historyEq _ _ _ _ _) (.refl _)).eqTrans
    (Travel.Agreement.rangeSlot (earlier N h i hx 1))

def positions (k : Nat) (N p h u i b a d z c r x y f : Term n) :=
  let archive := Series.body k N h u i 3
  let q := fields a d (Series.saved k N h u i 2) (Series.handle k N h u i 2) z
  let board := restored k archive b q c r
  geometry k N p board (Series.saved k N h u i 0) (Series.handle k N h u i 0)
    (Series.handle k N h u i 1) (image k archive x) (image k archive y) (image k archive f)

/-- The witness, input and graph use three different reasons for the
required relations. Only the witness and archived domain need level
bounds. Neither the input nor graph has to be an archived position. -/
def establish (N p h d z c r : Term n)
    (he : Proof Δ (inBoard k u e)) (low : Proof Δ (Internal.lower i (level k u e)))
    (hF : Proof Δ (inBoard k u F))
    (hx : Proof Δ (inBoard k b x)) (hl : Proof Δ (inBoard k b l))
    (hy : Proof Δ (inBoard k b y)) (hf : Proof Δ (inBoard k b f))
    (lt : Proof Δ (mem (down b) (pair x l)))
    (bound : Proof Δ (Internal.lower i (level k b y)))
    (domain : Proof Δ (slot (Return.history a) e l))
    (graph : Proof Δ (slot (Return.history a) F f)) :
    Proof Δ (positions k N p h u i b a d z c r x y f) := by
  let archive := Series.body k N h u i 3
  let q := fields a d (Series.saved k N h u i 2) (Series.handle k N h u i 2) z
  have roof := Series.ordinaryAt (Δ := Δ) (l := 1) (h := 3) k N h u i (by decide)
  have key := Series.rangeAt (Δ := Δ) (l := 0) (h := 3) k N h u i (by decide)
  have dest := Series.rangeAt (Δ := Δ) (l := 1) (h := 3) k N h u i (by decide)
  have above := Series.firstAbove (h := 3) N h (by decide) he low
  have levelOK := replaceBound (.refl _) (copiedLevel archive q c r hy).symmEq bound
  exact .conjIntro (witness N p _ _ (copyBound archive q c r hy) (keepBound b q c r dest)
    (keepDot b q c r roof) levelOK)
    (.conjIntro (inputAcross N p _ _ d _ z c r hx hl (earlier N h i he 2) key lt above
      (beforeThird N h i he) domain)
      (graphAcross N p _ _ d _ z c r (earlier N h i hF 2) hf (beforeThird N h i hF)
        graph (Series.remembers N h i hF)))

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
