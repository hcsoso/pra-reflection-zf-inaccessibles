import TimeTravelZF.BoundaryRegionClosure
import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydArrows
import TimeTravelZF.BoundaryCommandRegion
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


def across (ok : Proof Δ (Identity.coherent k b)) (hit : Proof Δ (Return.same b x y)) :
    Proof Δ (.conj (inBoard k b x) (.conj (inBoard k b y)
      (.conj (.eq (level k b x) (level k b y)) (.eq (cap k b x) (cap k b y))))) := by
  have info := Identity.read ok hit
  have hx := Proof.conjLeft info
  have hy := Proof.conjLeft (.conjRight info)
  exact .conjIntro hx (.conjIntro hy (transport hx hy (.conjRight (.conjRight info))))

def spread (graph : Proof Δ (.eq (parts b) (sat d g a)))
    (ok : Proof Δ (Identity.coherent k b)) (raw : Proof Δ (valid k b a)) :
    Proof Δ (valid k b (Ledger.Floyd.arrows d (eqPart d g) a)) := by
  have eq := (mapOne .leftCode graph).eqTrans (satEq _ _ _)
  refine build ?_
  intro P i j hit
  have rows := Ledger.Floyd.witness hit
  have base := read (PRA.under P raw) (.conjLeft rows)
  have left := across (PRA.under P ok) (changeMem (PRA.under P eq) (.conjLeft (.conjRight rows)))
  have right := across (PRA.under P ok) (changeMem (PRA.under P eq) (.conjRight (.conjRight rows)))
  exact .conjIntro (.conjLeft left) (.conjIntro (.conjLeft (.conjRight right))
    (replaceBound (.conjRight (.conjRight (.conjRight right)))
      (Proof.conjLeft (.conjRight (.conjRight left))).symmEq (.conjRight (.conjRight base))))

def board (k : Nat) (b : Term n) := valid k b (down b)

def saturate (graph : Proof Δ (.eq (parts b) (sat d g a)))
    (ok : Proof Δ (Identity.coherent k b)) (raw : Proof Δ (valid k b a)) :
    Proof Δ (board k b) :=
  change (((mapOne .rightCode graph).eqTrans (Grid.downEq d g a)).eqTrans (Grid.closeEq _ _))
    (stages _ _ (spread graph ok raw))

def regionOfEdge (ok : Proof Δ (board k b)) (hit : Proof Δ (mem (down b) (pair x j)))
    (hj : Proof Δ (slotBound k j)) : Proof Δ (Frame.inside k b x j) := by
  have data := read ok hit
  exact .conjIntro hj (.conjIntro (.conjLeft data)
    (replaceBound (fixedHeight true b hj) (.refl _) (.conjRight (.conjRight data))))

def closureLaw (k : Nat) (b d g a : Term n) :=
  Formula.imp (.eq (parts b) (sat d g a))
    (.imp (Identity.coherent k b) (.imp (valid k b a) (board k b)))

def closureInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (closureLaw k (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  unfold closureLaw
  repeat apply Proof.impIntro
  exact saturate (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
