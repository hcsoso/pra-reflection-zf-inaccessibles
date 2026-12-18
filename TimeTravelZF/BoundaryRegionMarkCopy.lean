import TimeTravelZF.BoundaryRegionNew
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

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Region
open Travel.Agreement.ProofTree.Depth


namespace Marks

def copy (u q : Term n) (old : Proof Δ (state k b)) :
    Proof Δ (valid k (output k u b q) (.binary (Machine.Trip.shifted k true) (companions b) (count u))) := by
  refine build ?_
  intro P x hit
  have data := Color.unmap (Machine.Trip.edge k true) (companions b) (count u) hit
  have row := read (PRA.under P old) (Color.slotMem (Inputs.available (Proof.conjLeft data)))
  have key := (Proof.conjRight data).eqTrans
    ((mapTwo (Machine.Trip.edge k true) (PairRange.allPairs _).symmEq (.refl _)).eqTrans (shiftBoth _ _ _ _))
  have src := actualSlot (Proof.conjLeft row) (Proof.conjRight row)
  exact cast (rightField key).symmEq (.conjIntro (Identity.onRight u q (.conjLeft row))
    (ordinaryBound (rightOrdinary u q src)))

def merge (q : Term n) (page : Proof Δ (state k u)) (old : Proof Δ (state k b)) :
    Proof Δ (state k (output k u b q)) := by
  have eq := leftField (rightField (rightField (outputEq (Δ := Δ) k u b q)))
  exact change (eq.eqTrans (stampEq k u b q)) (append (extend page (Identity.onLeft b q)) (copy u q old))

end Marks

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
