import TimeTravelZF.BoundaryMergeLinks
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

def connected (hx : Proof Δ (Internal.lower (width k u) (.unary .succ x)))
    (hy : Proof Δ (Internal.lower (width k b) (.unary .succ y)))
    (hit : Proof Δ (mem (glued k u b q) (pair x (image k u y)))) :
    Proof Δ (Return.same (output k u b q) x (image k u y)) := by
  have l := leftBound b q hx
  have r := rightBound u q hy
  exact changeMem (mapOne .leftCode (diagramEq k u b q))
    (changeMem (mapOne .leftCode (Permanent.closeEq _ _ _ _))
      (changeMem ((satEq _ _ _).eqTrans (Grid.closeEq _ _))
        (through l r (edge l r (Travel.Agreement.direct hit)) _)))

def viaParameter (d j z : Term n)
    (hx : Proof Δ (Internal.lower (width k u) (.unary .succ x)))
    (hy : Proof Δ (Internal.lower (width k b) (.unary .succ y)))
    (l : Proof Δ (slot (Return.history v) i x)) (r : Proof Δ (slot (Return.history a) i y)) :
    Proof Δ (Return.same (Return.copied k b a d u v j z) x (image k u y)) :=
  connected hx hy (changeMem (links _ _ _ _ _ _ _ _) (catLeft _ (catRight _ (parameterHit k u l r))))

def viaLower (a v z : Term n)
    (hx : Proof Δ (Internal.lower (width k u) (.unary .succ x)))
    (hy : Proof Δ (Internal.lower (width k b) (.unary .succ y)))
    (live : Proof Δ (slot (Return.history d) x y)) (lt : Proof Δ (mem (down u) (pair x j))) :
    Proof Δ (Return.same (Return.copied k b a d u v j z) x (image k u y)) :=
  connected hx hy (changeMem (links _ _ _ _ _ _ _ _) (catRight _ (lowerHit hx live lt)))

def stillPresent (N p : Term n) (hx : Proof Δ (Internal.lower (width k u) (.unary .succ x))) :
    Proof Δ (Internal.lower (width k (Return.now k N p u)) (.unary .succ x)) :=
  replaceBound (widthAfter _ _ _ _ _ _ _ _).symmEq (.refl _) (withinNext hx)

def input (N p a z : Term n) (hx : Proof Δ (Internal.lower (width k u) (.unary .succ x)))
    (lt : Proof Δ (mem (down u) (pair x j))) :
    Proof Δ (Return.same (Return.joined k N p u a j z) x (image k u x)) :=
  viaLower a a z hx (stillPresent N p hx)
    ((mapTwo Lists.lookup (Return.historyEq _ _ _ _ _) (.refl x)).eqTrans
      (Travel.Agreement.rangeSlot hx)) lt

def parameter (N p j z : Term n)
    (hx : Proof Δ (Internal.lower (width k u) (.unary .succ x)))
    (saved : Proof Δ (slot (Return.history a) i x)) :
    Proof Δ (Return.same (Return.joined k N p u a j z) x (image k u x)) :=
  viaParameter _ j z hx (stillPresent N p hx) saved saved

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
