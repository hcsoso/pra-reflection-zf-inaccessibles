import TimeTravelZF.BoundaryRegionGraph
import TimeTravelZF.BoundaryPositiveEdges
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


def birth (ok : Proof Δ (Identity.coherent k b)) (old : Proof Δ (board k b))
    (extra : Proof Δ (valid k (afterBirth k N p b c (tag i f e)) e)) :
    Proof Δ (board k (afterBirth k N p b c (tag i f e))) := by
  have graph := leftField (rightField (afterEq (Δ := Δ) k N p b c i f e))
  have retained : Proof Δ (valid k (afterBirth k N p b c (tag i f e)) (down b)) :=
    extend old (fun hx => replaceBound (widthAfter _ _ _ _ _ _ _ _).symmEq (.refl _) (withinNext hx))
      (Frame.birthSlot N p c i f e)
  exact close graph (sameDots k N p b c i f e) (Identity.birth N p c i f e ok)
    (change (extrasEq N p b c i f e) (append retained extra))

def birthLaw (k : Nat) (N p b c i f e : Term n) :=
  let next := afterBirth k N p b c (tag i f e)
  Formula.imp (Identity.coherent k b) (.imp (board k b) (.imp (valid k next e) (board k next)))

def birthInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (birthLaw k
      (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))) := by
  repeat apply Proof.allIntro
  unfold birthLaw
  dsimp only
  repeat apply Proof.impIntro
  exact birth (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
