import TimeTravelZF.BoundaryRegionCopy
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


def ordinaryTarget (k : Nat) (b z : Term n) :=
  Formula.conj (inBoard k b z) (Internal.lower z (.numeral k))

def bridgeArrow (q : Term n) (hz : Proof Δ (ordinaryTarget k b z))
    (hx : Proof Δ (inBoard k u x)) (le : Proof Δ (Internal.lower (level k b z) (level k u x))) :
    Proof Δ (ordered k (output k u b q) x (image k u z)) := by
  have l := Identity.onLeft b q hx
  have r := Identity.onRight u q (Proof.conjLeft hz)
  have keep := Frame.levelOfPrefix hx (leftOrdinary b q)
  have src := actualSlot (Proof.conjLeft hz) (Proof.conjRight hz)
  have capEq := (rawHeight true (rightOrdinary u q src)).eqTrans
    ((carryLevel _ _ _).eqTrans (rawLevel src).symmEq)
  exact .conjIntro l (.conjIntro r (replaceBound capEq.symmEq keep.symmEq le))

def bridgesValid (a d v j u : Term n) (hz : Proof Δ (ordinaryTarget k b z)) :
    Proof Δ (valid k (output k u b (fields a d v j z))
      (.ternary (Machine.Trip.bridgeCode k) u b (fields a d v j z))) := by
  have eq := (bridgeEq (Δ := Δ) k u b a d v j z).eqTrans
    (Target.intoLaw.prove Target.intoRules _ _ .zero)
  refine change eq (build ?_)
  intro P x y hit
  have data := Color.unmap .pairCode (.binary (Machine.region k) u (level k b z)) (image k u z) hit
  have info := regionMember (k := k) (b := u) (i := level k b z)
    (Color.slotMem (Inputs.available (.conjLeft data)))
  have out := Proof.conjRight data
  exact cast ((leftField out).symmEq.eqTrans (pairFields.left _ _))
    ((rightField out).symmEq.eqTrans (pairFields.right _ _))
    (bridgeArrow _ (PRA.under P hz) (.conjLeft info) (.conjRight info))

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
