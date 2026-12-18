import TimeTravelZF.BoundaryBatchTrips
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

def shiftBoth (k : Nat) (u x y : Term n) :
    Proof Δ (.eq (.binary (Machine.Trip.edge k true) (pair x y) (count u))
      (pair (image k u x) (image k u y))) := by
  let ys : Fin 2 → Term n := Fin.cases (pair x y) (Fin.cases (count u) Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) ys) (pair x y)) := .equation (.proj 0 ys)
  exact binaryComp .pairCode _ _ ys
    (binaryComp (Machine.Trip.shift k) _ (.proj 1) ys (Target.left e) (.equation (.proj 1 ys)))
    (binaryComp (Machine.Trip.shift k) _ (.proj 1) ys (Target.right e) (.equation (.proj 1 ys)))

def copyMark (k : Nat) (u q : Term n) (hit : Proof Δ (mem (companions b) (pair x y))) :
    Proof Δ (mem (companions (output k u b q)) (pair (image k u x) (image k u y))) := by
  have read : Proof Δ (.eq (companions (output k u b q)) (stamps k u b q)) :=
    (mapOne .leftCode ((mapOne .rightCode ((mapOne .rightCode
      (outputEq _ _ _ _)).eqTrans (pairFields.right _ _))).eqTrans
        (pairFields.right _ _))).eqTrans (pairFields.left _ _)
  let op := Machine.Trip.edge k true
  refine changeMem (read.eqTrans (stampEq _ _ _ _)) (catRight _ ?_)
  exact (mapTwo Lists.member (.refl _) (shiftBoth k u x y).symmEq).eqTrans
    (.impElim ((Travel.Anchor.mapLaw op).prove (Travel.Anchor.mapRules _) _ _ _) hit)

def copySelf (u q : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (Return.same (output k u b q) (image k u x) (image k u x)) :=
  changeMem (mapOne .leftCode (diagramEq k u b q))
    (changeMem (mapOne .leftCode (Permanent.closeEq _ _ _ _))
      (reflexive _ _ (rightBound u q hx)))

def shiftRoof (k : Nat) (u i t c h : Term n) :=
  dot i .one t c (translated k u h)

def restEq (k : Nat) (u i t c h : Term n) :
    Proof Δ (.eq (.unary .rightCode (shiftRoof k u i t c h))
      (pair .one (pair t (pair c (translated k u h))))) := pairFields.right _ _

def shiftFlag (k : Nat) (u i t c h : Term n) :
    Proof Δ (.eq (.unary Machine.Trip.flag (shiftRoof k u i t c h)) .one) := by
  let ys : Fin 1 → Term n := Fin.cases (shiftRoof k u i t c h) Fin.elim0
  exact Target.left (xs := ys) (f := .rightCode) (restEq _ _ _ _ _ _)

def shiftTime (k : Nat) (u i t c h : Term n) :
    Proof Δ (.eq (Return.tick (shiftRoof k u i t c h)) t) := by
  let ys : Fin 1 → Term n := Fin.cases (shiftRoof k u i t c h) Fin.elim0
  exact Target.left (Target.right (xs := ys) (f := .rightCode) (restEq _ _ _ _ _ _))

def shiftCredit (k : Nat) (u i t c h : Term n) :
    Proof Δ (.eq (Return.credit (shiftRoof k u i t c h)) c) := by
  let ys : Fin 1 → Term n := Fin.cases (shiftRoof k u i t c h) Fin.elim0
  exact Target.left (Target.right (Target.right (xs := ys) (f := .rightCode) (restEq _ _ _ _ _ _)))

def shiftHistory (k : Nat) (u i t c : Term n) (hit : Proof Δ (slot h j x)) :
    Proof Δ (slot (Return.history (shiftRoof k u i t c h)) j (image k u x)) := by
  let ys : Fin 1 → Term n := Fin.cases (shiftRoof k u i t c h) Fin.elim0
  have hist := Target.right (Target.right (Target.right (xs := ys) (f := .rightCode)
    (restEq (Δ := Δ) k u i t c h)))
  exact (mapTwo Lists.lookup hist (.refl _)).eqTrans (savedSlot k u hit)

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
