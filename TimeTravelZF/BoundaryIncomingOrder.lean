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

variable {e : Term n}
def restoredGraph (k : Nat) (u b q c r : Term n) :
    Proof Δ (.eq (fst (snd (restored k u b q c r)))
      (sat (width k (joined k u b q)) (glued k u b q)
        (cat (arrowsAt k u b q) (automatic k (joined k u b q))))) :=
  (mapOne .leftCode (pairFields.right _ _)).eqTrans
    ((pairFields.left _ _).eqTrans (Permanent.closeEq _ _ _ _))

def aligned (d j z c r : Term n) (hx : Proof Δ (inBoard k u x))
    (hy : Proof Δ (inBoard k b y))
    (left : Proof Δ (slot (Return.history v) i x))
    (right : Proof Δ (slot (Return.history a) i y)) :
    Proof Δ (Return.same (restored k u b (fields a d v j z) c r) x (image k u y)) := by
  have eq := viaParameter d j z hx hy left right
  exact changeMem (mapOne .leftCode ((restoredGraph _ _ _ _ _ _).eqTrans
    ((diagramEq _ _ _ _).eqTrans (Permanent.closeEq _ _ _ _)).symmEq)) eq

/-- The incoming edge ends at the right copy of the domain. The
parameter link changes that endpoint to the archived domain. The
archived edge then takes us to the restored key. -/
def incoming (d j z c r : Term n) (hx : Proof Δ (inBoard k b x))
    (hy : Proof Δ (inBoard k b y)) (he : Proof Δ (inBoard k u e))
    (hl : Proof Δ (inBoard k u l))
    (lt : Proof Δ (mem (down b) (pair x y)))
    (old : Proof Δ (mem (down u) (pair e l)))
    (left : Proof Δ (slot (Return.history v) i e))
    (right : Proof Δ (slot (Return.history a) i y)) :
    Proof Δ (mem (down (restored k u b (fields a d v j z) c r)) (pair (image k u x) l)) := by
  let q := fields a d v j z
  have link : Proof Δ (mem (glued k u b q) (pair e (image k u y))) :=
    changeMem (links _ _ _ _ _ _ _ _) (catLeft _ (catRight _ (parameterHit k u left right)))
  have X := rightBound u q hx
  have E := leftBound b q he
  have L := leftBound b q hl
  exact changeMem (mapOne .rightCode (restoredGraph _ _ _ _ _ _))
    (chain _ X E L (mixed X (rightBound u q hy) E (catLeft _ (rightArrow k u q lt)) link)
      (downKeep _ E L (catLeft _ (leftArrow k b q old))))

def inputAcross (N p f o d j z c r : Term n) (hx : Proof Δ (inBoard k b x))
    (hy : Proof Δ (inBoard k b y)) (he : Proof Δ (inBoard k u e))
    (hl : Proof Δ (inBoard k u l))
    (lt : Proof Δ (mem (down b) (pair x y)))
    (old : Proof Δ (mem (down u) (pair e l)))
    (left : Proof Δ (slot (Return.history v) i e))
    (right : Proof Δ (slot (Return.history a) i y)) :
    let board := restored k u b (fields a d v j z) c r
    Proof Δ (Return.same (Return.joined k N p board f l o) (image k u x)
      (image k board (image k u x))) :=
  Merge.input N p f o (copyBound u _ c r hx)
    (incoming d j z c r hx hy he hl lt old left right)

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
