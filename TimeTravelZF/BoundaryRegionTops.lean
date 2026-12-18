import TimeTravelZF.BoundaryRegionRoof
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


def topMember (hit : Proof Δ (mem (.binary (Machine.tops k) b i) x)) :
    Proof Δ (mem (down b) (pair i x)) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases i Fin.elim0)
  have w := unaryComp (Δ := Δ) (Machine.width k) (.proj 0) ys (.equation (.proj 0 ys))
  have eq := binaryComp (Lists.selectBy (Machine.topTest k)) _ .pairCode ys
    (unaryComp Lists.indices _ ys w) (.refl _)
  have data := Color.unselect (changeMem eq.symmEq hit)
  let vs : Fin 2 → Term n := Fin.cases x (Fin.cases (pair b i) Fin.elim0)
  have arg : Proof Δ (.eq (.app (.proj 1) vs) (pair b i)) := .equation (.proj 1 vs)
  have edges := unaryComp .rightCode _ vs (unaryComp .leftCode _ vs
    (unaryComp .rightCode _ vs (Target.left arg)))
  have key := binaryComp .pairCode _ (.proj 0) vs (Target.right arg) (.equation (.proj 0 vs))
  exact (binaryComp Lists.member _ _ vs edges key).symmEq.eqTrans
    (.conjRight (Color.both (.conjRight data)))

def fromNew (N p c f e : Term n) (prior : Proof Δ (ordered k b i x)) :
    Proof Δ (ordered k (afterBirth k N p b c (tag (level k b i) f e)) (width k b) x) := by
  let dst := afterBirth k N p b c (tag (level k b i) f e)
  have w := widthAfter (Δ := Δ) k N p b c (level k b i) f e
  have hx := Proof.conjLeft (Proof.conjRight prior)
  have live : Proof Δ (inBoard k dst x) := replaceBound w.symmEq (.refl _) (withinNext hx)
  have same := transport hx live (Identity.intro hx live
    (Identity.keep hx (Frame.birthSlot N p c (level k b i) f e)))
  exact .conjIntro (replaceBound w.symmEq (.refl _) (withinSelf _)) (.conjIntro live
    (replaceBound (.conjRight same) (bornLevel k N p b c (level k b i) f e).symmEq
      (.conjRight (.conjRight prior))))

def fromSlot (hit : Proof Δ (mem (.binary Machine.fromSlot g d) (pair x y))) :
    Proof Δ (.conj (.eq d x) (mem g y)) := by
  let op : Program 2 := pairCode.apply₂ (.proj 1) (.proj 0)
  let j := Exit.pos (mapped op g d) (pair x y)
  let a := Env.get g j
  have data := Color.unmap op g d hit
  let vs : Fin 2 → Term n := Fin.cases a (Fin.cases d Fin.elim0)
  have eq := (Proof.conjRight data).eqTrans (binaryComp .pairCode (.proj 1) (.proj 0) vs
    (.equation (.proj 1 vs)) (.equation (.proj 0 vs)))
  exact .conjIntro ((leftField eq).symmEq.eqTrans (pairFields.left _ _))
    ((mapTwo Lists.member (.refl _) ((pairFields.right _ _).symmEq.eqTrans (rightField eq))).eqTrans
      (Color.slotMem (Inputs.available (.conjLeft data))))

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
