import TimeTravelZF.BoundaryTransportLaw
import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydBoard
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

def belowEq (b : Term n) :
    Proof Δ (.eq (.unary Machine.Trip.down b) (down b)) := by
  let ys : Fin 1 → Term n := Fin.cases b Fin.elim0
  exact unaryComp .rightCode _ ys (unaryComp .leftCode .rightCode ys (.refl _))

def arrowsEq (k : Nat) (u b q : Term n) :
    Proof Δ (.eq (arrowsAt k u b q)
      (cat (cat (down u) (.binary (Machine.Trip.shifted k true) (down b) (count u)))
        (.ternary (Machine.Trip.bridgeCode k) u b q))) := by
  let ys : Fin 3 → Term n := Fin.cases u (Fin.cases b (Fin.cases q Fin.elim0))
  have old := (unaryComp (Δ := Δ) Machine.Trip.down (.proj 0) ys
    (.equation (.proj 0 ys))).eqTrans (belowEq u)
  have now := (unaryComp (Δ := Δ) Machine.Trip.down (.proj 1) ys
    (.equation (.proj 1 ys))).eqTrans (belowEq b)
  exact binaryComp Lists.append _ (Machine.Trip.bridgeCode k) ys
    (binaryComp Lists.append _ _ ys old
      (binaryComp (Machine.Trip.shifted k true) _ _ ys now (offsetEq _ _ _))) (.refl _)

def leftArrow (k : Nat) (b q : Term n) (hit : Proof Δ (mem (down u) (pair x y))) :
    Proof Δ (mem (arrowsAt k u b q) (pair x y)) :=
  changeMem (arrowsEq _ _ _ _) (catLeft _ (catLeft _ hit))

def rightArrow (k : Nat) (u q : Term n) (hit : Proof Δ (mem (down b) (pair x y))) :
    Proof Δ (mem (arrowsAt k u b q) (pair (image k u x) (image k u y))) := by
  let op := Machine.Trip.edge k true
  refine changeMem (arrowsEq _ _ _ _) (catLeft _ (catRight _ ?_))
  exact (mapTwo Lists.member (.refl _) (shiftBoth k u x y).symmEq).eqTrans
    (.impElim ((Travel.Anchor.mapLaw op).prove (Travel.Anchor.mapRules _) _ _ _) hit)

def mixed (hx : Proof Δ (Internal.lower d (.unary .succ x)))
    (hy : Proof Δ (Internal.lower d (.unary .succ y)))
    (hz : Proof Δ (Internal.lower d (.unary .succ z)))
    (hit : Proof Δ (mem a (pair x y))) (link : Proof Δ (mem g (pair z y))) :
    Proof Δ (mem (snd (sat d g a)) (pair x z)) := by
  have self := changeMem (satEq d g a).symmEq (reflexive g a hx)
  have rev := changeMem (Grid.closeEq d (Grid.address Grid.glue d g))
    (through hy hz (edge hy hz (Travel.Agreement.reverse link)) d)
  exact changeMem ((downEq d g a).eqTrans (Grid.closeEq _ _))
    (through hx hz (edge hx hz (arrowPass self rev hit)) d)

open Travel.Agreement.ProofTree.Depth.Ledger in
def chain (g : Term n) (hx : Proof Δ (Internal.lower d (.unary .succ x)))
    (hy : Proof Δ (Internal.lower d (.unary .succ y)))
    (hz : Proof Δ (Internal.lower d (.unary .succ z)))
    (left : Proof Δ (mem (snd (sat d g a)) (pair x y)))
    (right : Proof Δ (mem (snd (sat d g a)) (pair y z))) :
    Proof Δ (mem (snd (sat d g a)) (pair x z)) :=
  Floyd.compose (Floyd.transport (.refl _) (downEq d g a) (Floyd.completed _ _))
    hx hy hz hy left right

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
