import TimeTravelZF.BoundaryCollectionGeometry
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

def challengeResult (k : Nat) (N p s b h g m o c r i j z a d x y f : Term n) :=
  let base := chargedBody g m o (.unary .succ c) r
  let pivot := Series.handle k N h base i 2
  let v := Series.saved k N h base i 2
  Formula.conj (consecutive k N p (firstTape k s j z z pivot) b
    (fields a d v pivot z) h g m o c r i)
    (positions k N p h base i b a d z c r x y f)

/-- Legality, final machine state and the three geometric conclusions
of the positive collection challenge, with a common pair of returns. -/
def challenge
    (prev : Proof Δ (.eq (resultAt k N s) (.unary .succ (pair p b))))
    (paid : Proof Δ (nonzeroTerm N))
    (mark : Proof Δ (mem (companions b) (pair j z)))
    (key : Proof Δ (Return.ordinary k b j a))
    (marker : Proof Δ (Return.ordinary k b z d))
    (flag : Proof Δ (.eq (.unary Machine.Trip.flag d) .one))
    (past : Proof Δ (slot p (Return.tick d) (Series.body k N h (chargedBody g m o (.unary .succ c) r) i 3)))
    (seen : Proof Δ (slot (Return.history d) (Series.handle k N h (chargedBody g m o (.unary .succ c) r) i 2) w))
    (pos : Proof Δ (nonzeroTerm (Return.credit a)))
    (same : Proof Δ (Return.same b w j))
    (time : Proof Δ (.eq (Return.tick (Series.saved k N h (chargedBody g m o (.unary .succ c) r) i 2)) (Return.tick a)))
    (he : Proof Δ (inBoard k (chargedBody g m o (.unary .succ c) r) e))
    (low : Proof Δ (Internal.lower i (level k (chargedBody g m o (.unary .succ c) r) e)))
    (hF : Proof Δ (inBoard k (chargedBody g m o (.unary .succ c) r) F))
    (hx : Proof Δ (inBoard k b x))
    (hl : Proof Δ (inBoard k b l))
    (hy : Proof Δ (inBoard k b y))
    (hf : Proof Δ (inBoard k b f))
    (lt : Proof Δ (mem (down b) (pair x l)))
    (bound : Proof Δ (Internal.lower i (level k b y)))
    (domain : Proof Δ (slot (Return.history a) e l))
    (graph : Proof Δ (slot (Return.history a) F f)) :
    Proof Δ (challengeResult k N p s b h g m o c r i j z a d x y f) :=
  .conjIntro (fromThird prev (transported mark key marker flag past seen pos same time) paid)
    (establish N p h d z c r he low hF hx hl hy hf lt bound domain graph)

def challengeLaw (k : Nat) (N p s b h g m o c r i j z a d w e F x l y f : Term n) :=
  let base := chargedBody g m o (.unary .succ c) r
  let pivot := Series.handle k N h base i 2
  let v := Series.saved k N h base i 2
  Formula.imp (.eq (resultAt k N s) (.unary .succ (pair p b)))
    (.imp (nonzeroTerm N)
    (.imp (mem (companions b) (pair j z))
    (.imp (Return.ordinary k b j a)
    (.imp (Return.ordinary k b z d)
    (.imp (.eq (.unary Machine.Trip.flag d) .one)
    (.imp (slot p (Return.tick d) (Series.body k N h base i 3))
    (.imp (slot (Return.history d) pivot w)
    (.imp (nonzeroTerm (Return.credit a))
    (.imp (Return.same b w j)
    (.imp (.eq (Return.tick v) (Return.tick a))
    (.imp (inBoard k base e)
    (.imp (Internal.lower i (level k base e))
    (.imp (inBoard k base F)
    (.imp (inBoard k b x)
    (.imp (inBoard k b l)
    (.imp (inBoard k b y)
    (.imp (inBoard k b f)
    (.imp (mem (down b) (pair x l))
    (.imp (Internal.lower i (level k b y))
    (.imp (slot (Return.history a) e l)
    (.imp (slot (Return.history a) F f)
    (challengeResult k N p s b h g m o c r i j z a d x y f))))))))))))))))))))))

set_option maxRecDepth 5000 in
def challengeInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (challengeLaw k (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact challenge
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
