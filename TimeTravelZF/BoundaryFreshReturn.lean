import TimeTravelZF.BoundaryReturnReads
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Return
open Sequence.Journey (addr)
variable {z w q : Term n}

/-- A level-zero marker remembers every earlier slot, including
parameters at higher levels. Its own level does not truncate the history. -/
def marker (k : Nat) (N p b : Term n) := record N p (width k b) .zero .one
def now (k : Nat) (N p b : Term n) := raiseAt k N p b .zero

def freshGuards (p : Term n) (paid : Proof Δ (nonzeroTerm N))
    (hx : Proof Δ (Internal.lower (width k b) (.unary .succ x)))
    (hit : Proof Δ (ordinary k b x a)) (amount : Proof Δ (.eq (credit a) N))
    (mark : Proof Δ (mem (companions b) (pair x z))) :
    Guards Δ k N (savedPage p b) (now k N p b) x z (width k b) x
      a (marker k N p b) b a x where
  companion := changeMem (marksAfter _ _ _ _ _ _ _ _) (catLeft _ mark)
  key := old _ _ _ _ _ _ hit
  marker := born _ _ _ _ _ _ _ _
  roof := flagEq _ _ _ _ _
  past := (mapTwo Lists.lookup (.refl _) (tickEq _ _ _ _ _)).eqTrans (Series.pageLast p b)
  pivot := hit
  image := (mapTwo Lists.lookup (historyEq _ _ _ _ _) (.refl _)).eqTrans
    (Travel.Agreement.rangeSlot hx)
  positive := liveEq amount.symmEq paid
  full := amount
  identified := selfAfter _ _ _ _ _ _ hx
  time := .refl _

def back (k : Nat) (t b x z : Term n) :=
  addMove k (request k t .zero) .travel (addr x z (width k b) x)
def joined (k : Nat) (N p b a x z : Term n) :=
  copied k (now k N p b) a (marker k N p b) b a x z
def outcome (k : Nat) (N p b t a x z : Term n) :=
  Formula.conj (.eq (.binary (game k).legal N (request k t .zero)) .one)
    (.conj (.eq (.binary (game k).legal N (back k t b x z)) .one)
      (.eq (resultAt k N (back k t b x z)) (.unary .succ (pair (savedPage p b) (joined k N p b a x z)))))

/-- The marker draw pays one unit. Returning restores the debited
board and keeps the enlarged archive. -/
def freshReturn (prev : Proof Δ (.eq (resultAt k N t)
      (.unary .succ (Target.board p d g m (.unary .succ c) r))))
    (paid : Proof Δ (nonzeroTerm N))
    (hx : Proof Δ (Internal.lower (width k (chargedBody d g m c r)) (.unary .succ x)))
    (hit : Proof Δ (ordinary k (chargedBody d g m c r) x a))
    (amount : Proof Δ (.eq (credit a) N))
    (mark : Proof Δ (mem (companions (chargedBody d g m c r)) (pair x z))) :
    Proof Δ (outcome k N p (chargedBody d g m c r) t a x z) := by
  have h := drawOne prev (roofPlan _ (k := k) (i := .zero) (fitOfGap (zeroAdd _)))
  have e := extend h (freshGuards p paid hx hit amount mark)
  exact .conjIntro (legal h) (.conjIntro (legal e) e)

def law (k : Nat) (N t p d g m c r x z a : Term n) :=
  let b := chargedBody d g m c r
  Formula.imp (.eq (resultAt k N t) (.unary .succ (Target.board p d g m (.unary .succ c) r)))
    (.imp (nonzeroTerm N) (.imp (Internal.lower (width k b) (.unary .succ x))
      (.imp (ordinary k b x a) (.imp (.eq (credit a) N)
        (.imp (mem (companions b) (pair x z)) (outcome k N p b t a x z))))))

def freshInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (law k (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5)
        (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro
    (freshReturn (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) assumeEq))))))

end Return
end TimeTravelZF.Inaccessible.Deduction.Permanent
