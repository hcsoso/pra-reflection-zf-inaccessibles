import TimeTravelZF.BoundaryMergeRoof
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

variable {h : Term n}

def paidFields (d v j z : Term n) (amount : Proof Δ (.eq (Return.credit a) N)) :
    Proof Δ (.eq (Return.credit (fst (fields a d v j z))) N) :=
  (mapOne Machine.Trip.credit (pairFields.left _ _)).eqTrans amount

def received (k : Nat) (N p u a j z i t h w x y : Term n) :=
  let b := Return.joined k N p u a j z
  let dest := image k u z
  let obj := dot i .one t (.unary .pred N) (translated k u h)
  Formula.conj (Return.ordinary k b dest obj)
    (.conj (.eq (.binary (Machine.roof k) b dest) .one)
      (.conj (.eq (level k b dest) i)
        (.conj (slot (Return.history obj) w (image k u x))
          (mem (down b) (pair y dest)))))

/-- The witness edge and the history slot refer to the very same
copied roof. No comparison between the witness and its copy is used. -/
def receive (p j : Term n)
    (hit : Proof Δ (Return.ordinary k u z (dot i .one t N h)))
    (amount : Proof Δ (.eq (Return.credit a) N))
    (saved : Proof Δ (slot h w x))
    (hy : Proof Δ (inBoard k u y))
    (hz : Proof Δ (inBoard k u z))
    (low : Proof Δ (Internal.lower i (level k u y))) :
    Proof Δ (received k N p u a j z i t h w x y) := by
  have old := Return.old N p .zero .zero .one (.binary (Machine.upperEdges k) u .zero) hit
  have paid := paidFields (Return.marker k N p u) a j z amount
  have roof := roofCopy u old paid saved
  exact .conjIntro (fullCopy u old paid) (.conjIntro (.conjLeft roof)
    (.conjIntro (.conjLeft (.conjRight roof))
      (.conjIntro (.conjRight (.conjRight roof)) (witness N p a j hy hz hit low))))

def receiveLaw (k : Nat) (N p u a j z i t h w x y : Term n) :=
  Formula.imp (Return.ordinary k u z (dot i .one t N h))
    (.imp (.eq (Return.credit a) N)
    (.imp (slot h w x)
    (.imp (inBoard k u y)
    (.imp (inBoard k u z)
    (.imp (Internal.lower i (level k u y))
      (received k N p u a j z i t h w x y))))))

def receiveInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (receiveLaw k (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6)
        (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact receive _ _
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
