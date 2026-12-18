import TimeTravelZF.BoundaryIdentityHistory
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

namespace Identity
open Travel.Agreement.ProofTree.Depth
variable {T U V M O W X Y Z I : Term n}

def parameterEdges (d j z : Term n)
    (pivot : Proof Δ (Picture.recordAt k p u v)) (key : Proof Δ (Picture.recordAt k p b a))
    (time : Proof Δ (.eq (Return.tick v) (Return.tick a))) :
    Proof Δ (good k (output k u b (fields a d v j z)) (params k u a v)) := by
  have left := Picture.movePage (mapTwo getDefault (.refl _) time) (.conjRight pivot)
  refine Color.zip _ _ ?_
  intro P i l r
  have len := View.mappedSize (Δ := P :: Δ) (Machine.Trip.shift k) (Return.history a) (count u)
  have bound := replaceBound len (.refl _) r
  have eq := Inputs.value (savedSlot k u (Inputs.available bound))
  have pair := Picture.common (PRA.under P left) (PRA.under P (.conjRight key)) l bound
  exact Color.cast (.refl _) eq.symmEq (cross _ pair)

def lowerEdges (q j : Term n)
    (marker : Proof Δ (Picture.recordAt k p b d))
    (past : Proof Δ (Travel.slot p (Return.tick d) u)) :
    Proof Δ (good k (output k u b q) (lowerLinks k u d j)) := by
  have picture := Picture.movePage (Inputs.value past) (.conjRight marker)
  refine Color.build ?_
  intro P i m hit
  have src := Color.unmap (Machine.Trip.edge k false) _ _ hit
  have chosen := Color.slotMem (Inputs.available (Proof.conjLeft src))
  have zipped := Proof.conjLeft (Color.unselect chosen)
  have both := Color.unzip zipped
  have l := replaceBound (Travel.Birth.rangeSize _) (.refl _) (Proof.conjLeft both)
  have e := Inputs.value (Travel.Agreement.rangeSlot l)
  have rhs := Proof.conjLeft (Proof.conjRight both)
  have addr := (Proof.conjRight (Proof.conjRight both)).eqTrans (mapTwo .pairCode e (.refl _))
  have out := (Proof.conjRight src).eqTrans ((mapTwo (Machine.Trip.edge k false) addr
    (.refl (count u))).eqTrans (edgeEq k u _ _))
  exact Color.project out (cross q (Picture.read (PRA.under P picture) rhs))

/-- The two new groups of identifications need different facts.
The key and pivot have a common page. The marker remembers the
restored board. No correspondence of the pivot itself to the key
is needed for this argument. -/
def trip (guard : Return.Guards Δ k N p b x z s j a d u v w)
    (old : Proof Δ (coherent k b)) (page : Proof Δ (coherent k u))
    (pivot : Proof Δ (Picture.recordAt k p u v))
    (key : Proof Δ (Picture.recordAt k p b a))
    (marker : Proof Δ (Picture.recordAt k p b d)) :
    Proof Δ (coherent k (output k u b (fields a d v j z))) := by
  let q := fields a d v j z
  have left : Proof Δ (good k (output k u b q) (fst (parts u))) :=
    extend page (onLeft b q) (leftOrdinary b q)
  have oldBoth := Color.change (samePairs k u b q) (Color.append left (oldEdges u q old))
  have params := parameterEdges d j z pivot key guard.time
  have lower := lowerEdges q j marker guard.past
  have all := Color.change (links k u b a d v j z) (Color.append (Color.append oldBoth params) lower)
  exact saturate ((diagramEq k u b q).eqTrans (Permanent.closeEq _ _ _ _)) (len _ _ _ _) all

end Identity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
