import TimeTravelZF.BoundaryShiftedPair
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

variable {e A B C D : Term n}

def carried (u : Term n) (hit : Proof Δ (Return.ordinary k b x (dot i .one t c h)))
    (enough : Proof Δ (Internal.lower c (cap q))) :
    Proof Δ (Return.ordinary k (output k u b q) (image k u x)
      (shiftRoof k u i t (cap q) h)) :=
  (rightOrdinary u q hit).eqTrans (mapOne .succ (carryEq _ _ _ _ _ _ enough))

/-- The current third and fourth roofs may already be copies. A new
paste shifts both ends of the mark and the fourth roof's saved position
in lockstep. The pivot is still read at the original time. -/
def carriedGuards (u : Term n)
    (mark : Proof Δ (mem (companions b) (pair x z)))
    (hx : Proof Δ (inBoard k b x))
    (key : Proof Δ (Return.ordinary k b x (dot i .one A c C)))
    (marker : Proof Δ (Return.ordinary k b z (dot i .one B r D)))
    (past : Proof Δ (slot p B (Series.body k N h e i 3)))
    (seen : Proof Δ (slot D (Series.handle k N h e i 2) x))
    (time : Proof Δ (.eq (Return.tick (Series.saved k N h e i 2)) A))
    (lowerKey : Proof Δ (Internal.lower c (cap q)))
    (lowerMarker : Proof Δ (Internal.lower r (cap q)))
    (pos : Proof Δ (nonzeroTerm (cap q))) :
    Return.Guards Δ k N p (output k u b q) (image k u x) (image k u z) (image k u z)
      (Series.handle k N h e i 2) (shiftRoof k u i A (cap q) C) (shiftRoof k u i B (cap q) D)
      (Series.body k N h e i 3) (Series.saved k N h e i 2) (image k u x) :=
  transported (copyMark k u q mark) (carried u key lowerKey) (carried u marker lowerMarker)
    (shiftFlag _ _ _ _ _ _) ((mapTwo Lists.lookup (.refl _) (shiftTime _ _ _ _ _ _)).eqTrans past)
    (shiftHistory _ _ _ _ _ seen) (liveEq (shiftCredit _ _ _ _ _ _).symmEq pos)
    (copySelf u q hx) (time.eqTrans (shiftTime _ _ _ _ _ _).symmEq)

def viaCopy (prev : Proof Δ (.eq (resultAt k N s) (.unary .succ (pair p (output k u b q)))))
    (mark : Proof Δ (mem (companions b) (pair x z)))
    (hx : Proof Δ (inBoard k b x))
    (key : Proof Δ (Return.ordinary k b x (dot i .one A l C)))
    (marker : Proof Δ (Return.ordinary k b z (dot i .one B o D)))
    (past : Proof Δ (slot p B (page k N h g m f c r i)))
    (seen : Proof Δ (slot D (Series.handle k N h (chargedBody g m f (.unary .succ c) r) i 2) x))
    (time : Proof Δ (.eq (Return.tick (Series.saved k N h (chargedBody g m f (.unary .succ c) r) i 2)) A))
    (lowerKey : Proof Δ (Internal.lower l (cap q)))
    (lowerMarker : Proof Δ (Internal.lower o (cap q)))
    (pos : Proof Δ (nonzeroTerm (cap q))) (paid : Proof Δ (nonzeroTerm N)) :
    let base := chargedBody g m f (.unary .succ c) r
    let j := Series.handle k N h base i 2
    let v := Series.saved k N h base i 2
    let Z := image k u z
    Proof Δ (consecutive k N p (firstTape k s (image k u x) Z Z j) (output k u b q)
      (fields (shiftRoof k u i A (cap q) C) (shiftRoof k u i B (cap q) D) v j Z)
      h g m f c r i) :=
  fromThird prev (carriedGuards u mark hx key marker past seen time lowerKey lowerMarker pos) paid

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
