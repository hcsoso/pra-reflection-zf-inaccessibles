import TimeTravelZF.BoundaryCollectionChallenge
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

def lesser : Program 2 := ifLt (.proj 0) (.proj 1) (.proj 0) (.proj 1)
def remaining (c q : Term n) := Term.binary lesser c (cap q)

def capWins (le : Proof Δ (Internal.lower c (cap q))) :
    Proof Δ (.eq (remaining c q) (cap q)) := by
  let ys : Fin 2 → Term n := Fin.cases c (Fin.cases (cap q) Fin.elim0)
  have cmp := (binaryComp (Δ := Δ) .sub (.proj 1) (.proj 0) ys
    (.equation (.proj 1 ys)) (.equation (.proj 0 ys))).eqTrans
    ((mapTwo .sub (.refl (cap q)) le.symmEq).eqTrans (subBound _ _))
  exact takeZero _ _ _ ys cmp (.equation (.proj 1 ys))

def oldWins (lt : Proof Δ (Internal.lower (cap q) (.unary .succ c))) :
    Proof Δ (.eq (remaining c q) c) := by
  let ys : Fin 2 → Term n := Fin.cases c (Fin.cases (cap q) Fin.elim0)
  exact less (.equation (.proj 0 ys)) (.equation (.proj 1 ys)) lt (.equation (.proj 0 ys))

def floor (old : Proof Δ (Internal.lower c L)) (cut : Proof Δ (Internal.lower (cap q) L)) :
    Proof Δ (Internal.lower (remaining c q) L) := by
  refine casesOf (P := Internal.lower c (cap q)) (Q := upper c (cap q))
    (Internal.compare c (cap q)) ?_ ?_
  · exact replaceBound (capWins assumeEq).symmEq (.refl _) (PRA.under _ cut)
  · exact replaceBound (oldWins (PairRange.strictBound assumeEq)).symmEq (.refl _) (PRA.under _ old)

/-- The key of a later trip may have more credit than an earlier copy.
In that case the earlier copy keeps its own credit. -/
def uncapped (k : Nat) (i t h u : Term n)
    (lt : Proof Δ (Internal.lower (cap q) (.unary .succ c))) :
    Proof Δ (.eq (.binary (Machine.Trip.carry k) (dot i .one t c h) (limits u q))
      (shiftRoof k u i t c h)) := by
  let ys : Fin 2 → Term n := Fin.cases (dot i .one t c h) (Fin.cases (limits u q) Fin.elim0)
  have src : Proof Δ (.eq (.app (.proj 0) ys) (dot i .one t c h)) := .equation (.proj 0 ys)
  have bounds : Proof Δ (.eq (.app (.proj 1) ys) (pair (count u) (cap q))) := .equation (.proj 1 ys)
  have rest := Target.right src
  have tail := Target.right rest
  have info := Target.right tail
  have old := Target.left info
  have hist := binaryComp (Machine.Trip.slots k) _ _ ys (Target.right info) (Target.left bounds)
  exact binaryComp .pairCode _ _ ys (Target.left src)
    (binaryComp .pairCode _ _ ys (Target.left rest)
      (binaryComp .pairCode _ _ ys (Target.left tail)
        (binaryComp .pairCode _ _ ys (less old (Target.right bounds) lt old) hist)))

def update (k : Nat) (i t h u c q : Term n) :
    Proof Δ (.eq (.binary (Machine.Trip.carry k) (dot i .one t c h) (limits u q))
      (shiftRoof k u i t (remaining c q) h)) := by
  refine casesOf (P := Internal.lower c (cap q)) (Q := upper c (cap q))
    (Internal.compare c (cap q)) ?_ ?_
  · have le : Proof (Internal.lower c (cap q) :: Δ) (Internal.lower c (cap q)) := assumeEq
    exact (carryEq k i .one t h u le).eqTrans (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
        (mapTwo .pairCode (capWins le).symmEq (.refl _)))))
  · have lt : Proof (upper c (cap q) :: Δ) (Internal.lower (cap q) (.unary .succ c)) :=
      PairRange.strictBound assumeEq
    exact (uncapped k i t h u lt).eqTrans (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
        (mapTwo .pairCode (oldWins lt).symmEq (.refl _)))))

def copy (u q : Term n) (hit : Proof Δ (Return.ordinary k b x (dot i .one t c h))) :
    Proof Δ (Return.ordinary k (output k u b q) (image k u x)
      (shiftRoof k u i t (remaining c q) h)) :=
  (rightOrdinary u q hit).eqTrans (mapOne .succ (update _ _ _ _ _ _ _))

end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
