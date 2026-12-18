import TimeTravelZF.BoundaryReserveUse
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

namespace Reserve
variable {A B C D E F L H J : Term n}

def startLaw (k : Nat) (N h u i E F : Term n) :=
  Formula.imp (inBoard k u E)
    (.imp (inBoard k u F)
    (state k N h u i E F (Series.logAt k N h u i 4) (Series.body k N h u i 4)
      (Series.handle k N h u i 2) (Series.handle k N h u i 3) N
      (indices (Series.handle k N h u i 2)) (indices (Series.handle k N h u i 3)) E F N))

set_option maxRecDepth 5000 in
def startInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all
      (startLaw k (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact pack (initial _ _ _
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))

def batchLaw (k len : Nat) (N h u i E F p d g m r s j z c C D l f L t a : Term n) :=
  Formula.imp (.eq (resultAt k N t) (.unary .succ (Target.board p d g m (.unary .succ r) s)))
    (.imp (Internal.lower (.numeral k) a)
    (.imp (state k N h u i E F p (chargedBody d g m (.unary .succ r) s) j z c C D l f L)
    (drawn k N h u i E F p (chargedBody d g m r s) j z c C D l f L t a len)))

set_option maxRecDepth 5000 in
def batchInPRA (k len : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (batchLaw k len (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15)
        (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8)
        (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1)
        (.var 0)))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact draw len
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def move (v : Term n) (old : Proof Δ (state k N h u i E F p b j z c C D l f L))
    (cut : Proof Δ (Internal.lower (cap q) H)) (le : Proof Δ (Internal.lower L H)) :
    Proof Δ (shiftedState k N h u i E F p b j z c C D l f v q H) :=
  pack (shift v (unpack old) cut le)

def moveLaw (k : Nat) (N h u i E F p b j z c C D l f L v q H : Term n) :=
  Formula.imp (state k N h u i E F p b j z c C D l f L)
    (.imp (Internal.lower (cap q) H)
    (.imp (Internal.lower L H)
    (shiftedState k N h u i E F p b j z c C D l f v q H)))

set_option maxRecDepth 5000 in
def moveInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (moveLaw k (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12)
        (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5)
        (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact move _
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def consumeLaw (k : Nat) (N h g m o a r i E F p b j z c C D l f L s x y : Term n) :=
  Formula.imp (.eq (resultAt k N s) (.unary .succ (pair p b)))
    (.imp (nonzeroTerm N)
    (.imp (state k N h (chargedBody g m o (.unary .succ a) r) i E F p b j z c C D l f L)
    (.imp (Internal.lower L .one)
    (.imp (inBoard k (chargedBody g m o (.unary .succ a) r) E)
    (.imp (Internal.lower i (level k (chargedBody g m o (.unary .succ a) r) E))
    (.imp (inBoard k (chargedBody g m o (.unary .succ a) r) F)
    (.imp (inBoard k b x)
    (.imp (inBoard k b y)
    (.imp (mem (down b) (pair x l))
    (.imp (Internal.lower i (level k b y))
    (answer k N h g m o a r i p b j z c C D f s x y)))))))))))

set_option maxRecDepth 5000 in
def consumeInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (consumeLaw k (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16)
        (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9)
        (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2)
        (.var 1) (.var 0))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact usePair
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

end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
