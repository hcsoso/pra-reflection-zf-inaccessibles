import TimeTravelZF.BoundaryAgreementPath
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

variable {e : Term n}

def across (N p j z : Term n) (hx : Proof Δ (inBoard k u x))
    (hy : Proof Δ (inBoard k u y))
    (same : Proof Δ (Return.same u x y))
    (saved : Proof Δ (slot (Return.history a) i x)) :
    Proof Δ (Return.same (Return.joined k N p u a j z) y (image k u y)) := by
  let b := Return.now k N p u
  let d := Return.marker k N p u
  let q := fields a d a j z
  have left := leftLink k b a d a j z same
  have right := rightLink k u a d a j z (remember N p hx hy same)
  have link : Proof Δ (mem (glued k u b q) (pair x (image k u x))) :=
    changeMem (links _ _ _ _ _ _ _ _) (catLeft _ (catRight _ (parameterHit k u saved saved)))
  have hit := path (leftBound b q hy) (leftBound b q hx)
    (rightBound u q (stillPresent N p hx)) (rightBound u q (stillPresent N p hy)) left link right
  exact changeMem ((mapOne .leftCode ((diagramEq _ _ _ _).eqTrans
    (Permanent.closeEq _ _ _ _))).eqTrans (satEq _ _ _)) hit

/-- Only the archived representative has to occur in the key's
history. The incoming graph can have a different index and any level. -/
def graphAcross (N p l o d j z c r : Term n)
    (he : Proof Δ (inBoard k u e)) (hy : Proof Δ (inBoard k b y))
    (left : Proof Δ (slot (Return.history v) i e))
    (right : Proof Δ (slot (Return.history a) i y))
    (saved : Proof Δ (slot (Return.history f) w e)) :
    let board := restored k u b (fields a d v j z) c r
    Proof Δ (Return.same (Return.joined k N p board f l o) (image k u y)
      (image k board (image k u y))) :=
  across N p l o (keepBound b _ c r he) (copyBound u _ c r hy)
    (aligned d j z c r he hy left right) saved

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
