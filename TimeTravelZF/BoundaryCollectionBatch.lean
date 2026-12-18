import TimeTravelZF.BoundaryFreshReturn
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

def ready (k : Nat) (N p b i : Term n) (l h : Nat) :=
  let w := body k N p b i h
  let x := handle k N p b i l
  let a := saved k N p b i l
  Formula.conj (Return.ordinary k w x a)
    (.conj (.eq (Return.credit a) N)
      (.conj (.eq (.binary (Machine.roof k) w x) .one)
        (.conj (slot (logAt k N p b i h) (Return.tick a) (body k N p b i l))
          (.eq (Return.history a) (indices x)))))

def readyAt (k : Nat) (N p b i : Term n) (lt : l < h) :
    Proof Δ (ready k N p b i l h) := by
  have dot := ordinaryAt (Δ := Δ) k N p b i lt
  have page := archived (Δ := Δ) k N p b i lt
  have eq := Return.tickEq (Δ := Δ) N (logAt k N p b i l) (handle k N p b i l) i .one
  exact .conjIntro dot (.conjIntro (Return.creditEq _ _ _ _ _)
    (.conjIntro (ordinaryRoof dot) (.conjIntro
      ((mapTwo Lists.lookup (.refl _) eq).eqTrans page) (Return.historyEq _ _ _ _ _))))

def linked (k : Nat) (N p b i : Term n) (l h : Nat) :=
  let w := body k N p b i h
  let edge := pair (handle k N p b i l) (handle k N p b i (l+1))
  Formula.conj (mem (companions w) edge) (mem (down w) edge)

def linkedAt (k : Nat) (N p b i : Term n) (lt : l+1 < h) :
    Proof Δ (linked k N p b i l h) :=
  .conjIntro (markedAt k N p b i lt) (adjacent k N p b i lt)

/-- In the four-roof batch, the first pair is the pivot and collection
bound. The second pair is reserved for the first return. -/
def four (k : Nat) (N p b i : Term n) :=
  Formula.conj (ready k N p b i 0 4) (.conj (ready k N p b i 1 4)
    (.conj (ready k N p b i 2 4) (.conj (ready k N p b i 3 4)
      (.conj (linked k N p b i 0 4) (linked k N p b i 2 4)))))

def fourAt (k : Nat) (N p b i : Term n) : Proof Δ (four k N p b i) :=
  .conjIntro (readyAt _ _ _ _ _ (by decide)) (.conjIntro (readyAt _ _ _ _ _ (by decide))
    (.conjIntro (readyAt _ _ _ _ _ (by decide)) (.conjIntro (readyAt _ _ _ _ _ (by decide))
      (.conjIntro (linkedAt _ _ _ _ _ (by decide)) (linkedAt _ _ _ _ _ (by decide))))))

def facts (k : Nat) (N t p b i x f : Term n) :=
  let w := body k N p b i 4
  let key := handle k N p b i 0
  let Q := handle k N p b i 1
  let hist := Return.history (saved k N p b i 0)
  Formula.conj (.eq (.binary (game k).legal N (tapeAt k t i 4)) .one)
    (.conj (.eq (resultAt k N (tapeAt k t i 4)) (.unary .succ (stateAt k N p b i 4)))
    (.conj (four k N p b i) (.conj (mem (down w) (pair x key))
    (.conj (mem (down w) (pair Q i)) (.conj (slot hist x x) (slot hist f f))))))

def remembers (N p : Term n) (i : Term n)
    (hf : Proof Δ (Internal.lower (width k b) (.unary .succ f))) :
    Proof Δ (slot (Return.history (saved k N p b i 0)) f f) :=
  (mapTwo Lists.lookup (Return.historyEq _ _ _ _ _) (.refl f)).eqTrans (Travel.Agreement.rangeSlot hf)

def prepare (prev : Proof Δ (.eq (resultAt k N t)
      (.unary .succ (Target.board p d g m (.unary .succ c) r))))
    (hi : Proof Δ (slotBound k i))
    (hx : Proof Δ (Internal.lower (width k (chargedBody d g m c r)) (.unary .succ x)))
    (low : Proof Δ (Internal.lower i (level k (chargedBody d g m c r) x)))
    (hf : Proof Δ (Internal.lower (width k (chargedBody d g m c r)) (.unary .succ f))) :
    Proof Δ (facts k N t p (chargedBody d g m c r) i x f) := by
  have e := runEq prev (withinPrev hi) 3
  exact .conjIntro (legal e) (.conjIntro e (.conjIntro (fourAt _ _ _ _ _)
    (.conjIntro (firstAbove N p (by decide) hx low)
      (.conjIntro (underBoundary N p _ (by decide) hi)
        (.conjIntro (remembers N p i hx) (remembers N p i hf))))))

def law (k : Nat) (N t p d g m c r i x f : Term n) :=
  let b := chargedBody d g m c r
  Formula.imp (.eq (resultAt k N t) (.unary .succ (Target.board p d g m (.unary .succ c) r)))
    (.imp (slotBound k i) (.imp (Internal.lower (width k b) (.unary .succ x))
      (.imp (Internal.lower i (level k b x)) (.imp (Internal.lower (width k b) (.unary .succ f))
        (facts k N t p b i x f)))))

def collectionInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (law k (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5)
        (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (.impIntro (.impIntro
    (prepare (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) assumeEq)))))

end Series
end TimeTravelZF.Inaccessible.Deduction.Permanent
