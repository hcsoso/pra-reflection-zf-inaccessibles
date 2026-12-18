import TimeTravelZF.BoundaryRegionBirth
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


def regionMember (hit : Proof Δ (mem (.binary (Machine.region k) b i) x)) :
    Proof Δ (.conj (inBoard k b x) (Internal.lower i (level k b x))) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases i Fin.elim0)
  have w := unaryComp (Δ := Δ) (Machine.width k) (.proj 0) ys (.equation (.proj 0 ys))
  have eq := binaryComp (Lists.selectBy (Machine.regionTest k)) _ .pairCode ys
    (unaryComp Lists.indices _ ys w) (.refl _)
  have data := Color.unselect (changeMem eq.symmEq hit)
  let vs : Fin 2 → Term n := Fin.cases x (Fin.cases (pair b i) Fin.elim0)
  have arg : Proof Δ (.eq (.app (.proj 1) vs) (pair b i)) := .equation (.proj 1 vs)
  have lvl := binaryComp (Machine.level k) _ (.proj 0) vs (Target.left arg) (.equation (.proj 0 vs))
  exact .conjIntro (Color.indexBound (.conjLeft data)) (readLe lvl (Target.right arg) (.conjRight data))

def toNew (N p c f e : Term n) (hx : Proof Δ (inBoard k b x))
    (le : Proof Δ (Internal.lower i (level k b x))) :
    Proof Δ (ordered k (afterBirth k N p b c (tag i f e)) x (width k b)) := by
  have w := widthAfter (Δ := Δ) k N p b c i f e
  have old := Frame.levelOfPrefix hx (Frame.birthSlot N p c i f e)
  have capEq := (rawHeight true (born (Δ := Δ) k N p b c i f e)).eqTrans (pairFields.left _ _)
  exact .conjIntro (replaceBound w.symmEq (.refl _) (withinNext hx))
    (.conjIntro (replaceBound w.symmEq (.refl _) (withinSelf _))
      (replaceBound capEq.symmEq old.symmEq le))

def upperValid (k : Nat) (N p b c i : Term n) :
    Proof Δ (valid k (afterBirth k N p b c (roofLabel k b i)) (.binary (Machine.upperEdges k) b i)) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases i Fin.elim0)
  have w := unaryComp (Δ := Δ) (Machine.width k) (.proj 0) ys (.equation (.proj 0 ys))
  have eq := binaryComp Machine.toSlot (Machine.region k) _ ys (.refl _) w
  refine change eq (build ?_)
  intro P x y hit
  have data := Color.unmap .pairCode (.binary (Machine.region k) b i) (width k b) hit
  have info := regionMember (k := k) (b := b) (i := i) (Color.slotMem (Inputs.available (.conjLeft data)))
  have out := Proof.conjRight data
  exact cast ((leftField out).symmEq.eqTrans (pairFields.left _ _))
    ((rightField out).symmEq.eqTrans (pairFields.right _ _))
    (toNew N p c .one _ (.conjLeft info) (.conjRight info))

def roof (N p c i : Term n) (ok : Proof Δ (Identity.coherent k b)) (old : Proof Δ (board k b)) :
    Proof Δ (board k (afterBirth k N p b c (roofLabel k b i))) :=
  birth ok old (upperValid k N p b c i)

def roofs (N p i : Term n) (ok : Proof Δ (Identity.coherent k b)) (old : Proof Δ (board k b))
    (len : Nat) : Proof Δ (board k (Series.body k N p b i len)) := by
  have all : ∀ m, Proof Δ (.conj (Identity.coherent k (Series.body k N p b i m))
      (board k (Series.body k N p b i m))) := by
    intro m
    induction m with
    | zero => exact .conjIntro ok old
    | succ j ih =>
      exact .conjIntro (Identity.birth N (Series.logAt k N p b i j) (Series.flag j) i .one
        (.binary (Machine.upperEdges k) (Series.body k N p b i j) i) (.conjLeft ih))
        (roof N _ _ i (.conjLeft ih) (.conjRight ih))
  exact .conjRight (all len)

def twoRoofsInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (board k (Permanent.second k (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  exact roofs (.unary .succ (.var 1)) .zero (.var 0)
    (.conjLeft (.conjLeft (Identity.initial k (.var 1)))) (initial k (.var 1)) 2

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
