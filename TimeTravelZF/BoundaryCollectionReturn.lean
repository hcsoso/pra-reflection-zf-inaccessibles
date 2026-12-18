import TimeTravelZF.BoundaryMergeAgreement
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

variable {l f : Term n}
def inBoard (k : Nat) (u x : Term n) := Internal.lower (width k u) (.unary .succ x)

def geometry (k : Nat) (N p u a j z x y f : Term n) :=
  let h := Return.joined k N p u a j z
  Formula.conj (mem (down h) (pair y (image k u z)))
    (.conj (Return.same h x (image k u x)) (Return.same h f (image k u f)))

/-- The lower input and the saved graph use different clauses of the paste.
Only the witness needs an upper bound on its level. -/
def second (prev : Proof Δ (.eq (resultAt k N t) (.unary .succ (Target.board p d g m (.unary .succ c) r))))
    (paid : Proof Δ (nonzeroTerm N))
    (hj : Proof Δ (inBoard k (chargedBody d g m c r) j))
    (hit : Proof Δ (Return.ordinary k (chargedBody d g m c r) j a))
    (amount : Proof Δ (.eq (Return.credit a) N))
    (mark : Proof Δ (mem (companions (chargedBody d g m c r)) (pair j z)))
    (hz : Proof Δ (inBoard k (chargedBody d g m c r) z))
    (roof : Proof Δ (Return.ordinary k (chargedBody d g m c r) z (pair i l)))
    (hy : Proof Δ (inBoard k (chargedBody d g m c r) y))
    (low : Proof Δ (Internal.lower i (level k (chargedBody d g m c r) y)))
    (hx : Proof Δ (inBoard k (chargedBody d g m c r) x))
    (lt : Proof Δ (mem (down (chargedBody d g m c r)) (pair x j)))
    (hf : Proof Δ (inBoard k (chargedBody d g m c r) f))
    (saved : Proof Δ (slot (Return.history a) w f)) :
    Proof Δ (.conj (Return.outcome k N p (chargedBody d g m c r) t a j z)
      (geometry k N p (chargedBody d g m c r) a j z x y f)) :=
  .conjIntro (Return.freshReturn prev paid hj hit amount mark)
    (.conjIntro (witness N p a j hy hz roof low)
      (.conjIntro (input N p a z hx lt) (parameter N p j z hf saved)))

def secondLaw (k : Nat) (N t p d g m c r j z a i l x y f w : Term n) :=
  let u := chargedBody d g m c r
  Formula.imp (.eq (resultAt k N t) (.unary .succ (Target.board p d g m (.unary .succ c) r)))
    (.imp (nonzeroTerm N)
    (.imp (inBoard k u j)
    (.imp (Return.ordinary k u j a)
    (.imp (.eq (Return.credit a) N)
    (.imp (mem (companions u) (pair j z))
    (.imp (inBoard k u z)
    (.imp (Return.ordinary k u z (pair i l))
    (.imp (inBoard k u y)
    (.imp (Internal.lower i (level k u y))
    (.imp (inBoard k u x)
    (.imp (mem (down u) (pair x j))
    (.imp (inBoard k u f)
    (.imp (slot (Return.history a) w f)
      (.conj (Return.outcome k N p u t a j z) (geometry k N p u a j z x y f)))))))))))))))

set_option maxRecDepth 4000 in
def secondInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (secondLaw k (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact second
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
