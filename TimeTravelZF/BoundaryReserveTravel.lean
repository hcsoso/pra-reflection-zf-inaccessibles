import TimeTravelZF.BoundaryReserveLaws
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

def travelResult (k : Nat) (N h u i E F p b j z c C D l f t x y s r a d v g H : Term n) :=
  let tape := firstTape k t x y s r
  let q := fields a d g r y
  Formula.conj (.eq (.binary (game k).legal N tape) .one)
    (.conj (.eq (resultAt k N tape) (.unary .succ (pair p (output k v b q))))
      (shiftedState k N h u i E F p b j z c C D l f v q H))

def perform
    (prev : Proof Δ (.eq (resultAt k N t) (.unary .succ (pair p b))))
    (mark : Proof Δ (mem (companions b) (pair x y)))
    (key : Proof Δ (Return.ordinary k b x a))
    (marker : Proof Δ (Return.ordinary k b s d))
    (roof : Proof Δ (.eq (.unary Machine.Trip.flag d) .one))
    (past : Proof Δ (slot p (Return.tick d) v))
    (pivot : Proof Δ (Return.ordinary k v r g))
    (seen : Proof Δ (slot (Return.history d) r w))
    (full : Proof Δ (.eq (Return.credit g) N))
    (identified : Proof Δ (Return.same b w x))
    (stampEq : Proof Δ (.eq (Return.tick g) (Return.tick a)))
    (old : Proof Δ (state k N h u i E F p b j z c C D l f L))
    (enough : Proof Δ (Internal.lower (Return.credit a) (.unary .succ H)))
    (le : Proof Δ (Internal.lower L H)) :
    Proof Δ (travelResult k N h u i E F p b j z c C D l f t x y s r a d v g H) := by
  have pos := positiveOf (extendBound enough (fitOfGap ((succAdd .zero H).eqTrans (mapOne .succ (zeroAdd H)))))
  exact travel prev (w := w) ⟨mark,key,marker,roof,past,pivot,seen,pos,full,identified,stampEq⟩ old enough le

def performLaw (k : Nat) (N h u i E F p b j z c C D l f L t x y s r a d v g w H : Term n) :=
  Formula.imp (.eq (resultAt k N t) (.unary .succ (pair p b)))
    (.imp (mem (companions b) (pair x y))
    (.imp (Return.ordinary k b x a)
    (.imp (Return.ordinary k b s d)
    (.imp (.eq (.unary Machine.Trip.flag d) .one)
    (.imp (slot p (Return.tick d) v)
    (.imp (Return.ordinary k v r g)
    (.imp (slot (Return.history d) r w)
    (.imp (.eq (Return.credit g) N)
    (.imp (Return.same b w x)
    (.imp (.eq (Return.tick g) (Return.tick a))
    (.imp (state k N h u i E F p b j z c C D l f L)
    (.imp (Internal.lower (Return.credit a) (.unary .succ H))
    (.imp (Internal.lower L H)
    (travelResult k N h u i E F p b j z c C D l f t x y s r a d v g H))))))))))))))

set_option maxRecDepth 5000 in
def performInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (performLaw k (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20)
        (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13)
        (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6)
        (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact perform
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

def recover (v q : Term n) (old : Proof Δ (state k N h u i E F p b j z c C D l f L)) :
    Proof Δ (state k N h u i E F p (output k b v q) j z c C D l f L) :=
  pack (restore v q (unpack old))

def recoverLaw (k : Nat) (N h u i E F p b j z c C D l f L v q : Term n) :=
  Formula.imp (state k N h u i E F p b j z c C D l f L)
    (state k N h u i E F p (output k b v q) j z c C D l f L)

set_option maxRecDepth 5000 in
def recoverInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (recoverLaw k (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11)
        (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4)
        (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact recover _ _
    (.logical (.premise .zero))

end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
