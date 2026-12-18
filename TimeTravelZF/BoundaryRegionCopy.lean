import TimeTravelZF.BoundaryRegionPlan
import TimeTravelZF.BoundaryIncomingEdges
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


def copyArrow (u q : Term n) (old : Proof Δ (ordered k b x y)) :
    Proof Δ (ordered k (output k u b q) (image k u x) (image k u y)) := by
  have l := Proof.conjLeft old
  have r := Proof.conjLeft (Proof.conjRight old)
  have first := Identity.onRight u q l
  have second := Identity.onRight u q r
  have le := transport l first (Identity.intro l first (Identity.copied u q l))
  have re := transport r second (Identity.intro r second (Identity.copied u q r))
  exact .conjIntro first (.conjIntro second
    (replaceBound (.conjRight re) (.conjLeft le) (.conjRight (.conjRight old))))

def oldEdges (u q : Term n) (old : Proof Δ (board k b)) :
    Proof Δ (valid k (output k u b q) (.binary (Machine.Trip.shifted k true) (down b) (count u))) := by
  refine build ?_
  intro P i j hit
  have data := Color.unmap (Machine.Trip.edge k true) (down b) (count u) hit
  have row := Color.slotMem (Inputs.available (Proof.conjLeft data))
  have key := (Proof.conjRight data).eqTrans
    ((mapTwo (Machine.Trip.edge k true) (PairRange.allPairs _).symmEq (.refl _)).eqTrans (shiftBoth _ _ _ _))
  have prior := read (PRA.under P old) ((mapTwo Lists.member (.refl _) (PairRange.allPairs _)).eqTrans row)
  exact cast ((leftField key).symmEq.eqTrans (pairFields.left _ _))
    ((rightField key).symmEq.eqTrans (pairFields.right _ _)) (copyArrow u q prior)

def bothPages (q : Term n) (page : Proof Δ (board k u)) (old : Proof Δ (board k b)) :
    Proof Δ (valid k (output k u b q)
      (cat (down u) (.binary (Machine.Trip.shifted k true) (down b) (count u)))) :=
  append (extend page (Identity.onLeft b q) (leftOrdinary b q)) (oldEdges u q old)

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
