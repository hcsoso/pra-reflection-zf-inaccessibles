import TimeTravelZF.BoundaryRegionTops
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


def insertValid (N p c : Term n) (old : Proof Δ (board k b)) (hi : Proof Δ (inBoard k b i)) :
    Proof Δ (valid k (afterBirth k N p b c (insertLabel k b i)) (.binary (Machine.insertEdges k) b i)) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases i Fin.elim0)
  have w := unaryComp (Δ := Δ) (Machine.width k) (.proj 0) ys (.equation (.proj 0 ys))
  have eq := binaryComp .nodeCode _ _ ys
    (binaryComp .pairCode (.proj 1) _ ys (.equation (.proj 1 ys)) w)
    (binaryComp Machine.fromSlot (Machine.tops k) _ ys (.refl _) w)
  refine change eq (build ?_)
  intro P x y hit
  refine splitMem hit (.impIntro ?_) (.impIntro ?_)
  · have key : Proof (Formula.eq (pair i (width k b)) (pair x y) :: P :: Δ)
        (.eq (pair x y) (pair i (width k b))) := Proof.symmEq assumeEq
    exact cast ((leftField key).symmEq.eqTrans (pairFields.left _ _))
      ((rightField key).symmEq.eqTrans (pairFields.right _ _))
      (toNew N p c .zero _ (PRA.under _ (PRA.under P hi)) (withinSelf _))
  · have info := fromSlot (Δ := mem (.binary Machine.fromSlot (.binary (Machine.tops k) b i)
        (width k b)) (pair x y) :: P :: Δ)
      (g := .binary (Machine.tops k) b i) (d := width k b) (x := x) (y := y) assumeEq
    have prior := read (PRA.under _ (PRA.under P old)) (topMember (.conjRight info))
    exact cast (.conjLeft info) (.refl _) (fromNew N p c .zero _ prior)

def insert (N p c : Term n) (ok : Proof Δ (Identity.coherent k b))
    (old : Proof Δ (board k b)) (hi : Proof Δ (inBoard k b i)) :
    Proof Δ (board k (afterBirth k N p b c (insertLabel k b i))) :=
  birth ok old (insertValid N p c old hi)

def insertLaw (k : Nat) (N p b c i : Term n) :=
  Formula.imp (Identity.coherent k b) (.imp (board k b) (.imp (inBoard k b i)
    (board k (afterBirth k N p b c (insertLabel k b i)))))

def insertInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (insertLaw k (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))) := by
  repeat apply Proof.allIntro
  unfold insertLaw
  repeat apply Proof.impIntro
  exact insert _ _ _ (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
