import TimeTravelZF.BoundaryCarriedTrips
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

def carriedLaw (k : Nat) (N s p u b q x z i A l C B o D h g m f c r : Term n) :=
    let base := chargedBody g m f (.unary .succ c) r
    let j := Series.handle k N h base i 2
    let v := Series.saved k N h base i 2
    let Z := image k u z
    Formula.imp (.eq (resultAt k N s) (.unary .succ (pair p (output k u b q))))
      (.imp (mem (companions b) (pair x z))
      (.imp (inBoard k b x)
      (.imp (Return.ordinary k b x (dot i .one A l C))
      (.imp (Return.ordinary k b z (dot i .one B o D))
      (.imp (slot p B (page k N h g m f c r i))
      (.imp (slot D (Series.handle k N h (chargedBody g m f (.unary .succ c) r) i 2) x)
      (.imp (.eq (Return.tick (Series.saved k N h (chargedBody g m f (.unary .succ c) r) i 2)) A)
      (.imp (Internal.lower l (cap q))
      (.imp (Internal.lower o (cap q))
      (.imp (nonzeroTerm (cap q))
      (.imp (nonzeroTerm N)
      (consecutive k N p (firstTape k s (image k u x) Z Z j) (output k u b q)
      (fields (shiftRoof k u i A (cap q) C) (shiftRoof k u i B (cap q) D) v j Z)
      h g m f c r i))))))))))))

set_option maxRecDepth 4000 in
def carriedInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (carriedLaw k (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact viaCopy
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
