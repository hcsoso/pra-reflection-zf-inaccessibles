import TimeTravelZF.BoundaryDoubleReturn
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



/-- A transported third roof can have less than full credit. Its pivot
is the original third roof on the page saved by the fourth. -/
def transported (mark : Proof Δ (mem (companions b) (pair x z)))
    (key : Proof Δ (Return.ordinary k b x a))
    (marker : Proof Δ (Return.ordinary k b z d))
    (roof : Proof Δ (.eq (.unary Machine.Trip.flag d) .one))
    (past : Proof Δ (slot p (Return.tick d) (Series.body k N h u i 3)))
    (seen : Proof Δ (slot (Return.history d) (Series.handle k N h u i 2) w))
    (pos : Proof Δ (nonzeroTerm (Return.credit a)))
    (same : Proof Δ (Return.same b w x))
    (time : Proof Δ (.eq (Return.tick (Series.saved k N h u i 2)) (Return.tick a))) :
    Return.Guards Δ k N p b x z z (Series.handle k N h u i 2) a d
      (Series.body k N h u i 3) (Series.saved k N h u i 2) w where
  companion := mark
  key := key
  marker := marker
  roof := roof
  past := past
  pivot := Series.ordinaryAt (l := 2) (h := 3) _ _ _ _ _ (by decide)
  image := seen
  positive := pos
  full := Return.creditEq _ _ _ _ _
  identified := same
  time := time

def direct (k : Nat) (p u i : Term n) (paid : Proof Δ (nonzeroTerm N)) :
    Return.Guards Δ k N (Series.logAt k N p u i 4) (Series.body k N p u i 4)
      (Series.handle k N p u i 2) (Series.handle k N p u i 3) (Series.handle k N p u i 3) (Series.handle k N p u i 2)
      (Series.saved k N p u i 2) (Series.saved k N p u i 3) (Series.body k N p u i 3)
      (Series.saved k N p u i 2) (Series.handle k N p u i 2) := by
  have hx := Series.rangeAt (Δ := Δ) (l := 2) (h := 3) k N p u i (by decide)
  exact transported (Series.markedAt (l := 2) (h := 4) k N p u i (by decide))
    (Series.ordinaryAt (l := 2) (h := 4) k N p u i (by decide))
    (Series.ordinaryAt (l := 3) (h := 4) k N p u i (by decide))
    (Return.flagEq _ _ _ _ _)
    ((mapTwo Lists.lookup (.refl _) (Return.tickEq _ _ _ _ _)).eqTrans
      (Series.archived (l := 3) (h := 4) k N p u i (by decide)))
    ((mapTwo Lists.lookup (Return.historyEq _ _ _ _ _) (.refl _)).eqTrans
      (Travel.Agreement.rangeSlot hx))
    (liveEq (Return.creditEq _ _ _ _ _).symmEq paid)
    (Return.selfAfter _ _ _ _ _ _ hx) (.refl _)

def route (k : Nat) (N s p g m f c r i : Term n) :=
  let u := chargedBody g m f (.unary .succ c) r
  let j := Series.handle k N p u i 2
  let z := Series.handle k N p u i 3
  let v := Series.saved k N p u i 2
  let t := Series.tapeAt k s i 4
  Formula.conj (.eq (.binary (game k).legal N t) .one)
    (consecutive k N (Series.logAt k N p u i 4) (firstTape k t j z z j) (Series.body k N p u i 4)
      (fields v (Series.saved k N p u i 3) v j z) p g m f c r i)

/-- Four moves from two draw units. This instance takes the first
return immediately, with no intervening challenge. -/
def runRoute (prev : Proof Δ (.eq (resultAt k N s)
      (.unary .succ (Target.board p g m f (.unary .succ (.unary .succ c)) r))))
    (hi : Proof Δ (Internal.lower (.numeral k) i)) (paid : Proof Δ (nonzeroTerm N)) :
    Proof Δ (route k N s p g m f c r i) := by
  have step := Series.runEq prev hi 3
  exact .conjIntro (legal step) (fromThird step (direct k p _ i paid) paid)

def routeLaw (k : Nat) (N s p g m f c r i : Term n) :=
  Formula.imp (.eq (resultAt k N s)
      (.unary .succ (Target.board p g m f (.unary .succ (.unary .succ c)) r)))
    (.imp (Internal.lower (.numeral k) i) (.imp (nonzeroTerm N) (route k N s p g m f c r i)))

def routeInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (routeLaw k (.var 8) (.var 7) (.var 6) (.var 5) (.var 4)
        (.var 3) (.var 2) (.var 1) (.var 0))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact runRoute (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
