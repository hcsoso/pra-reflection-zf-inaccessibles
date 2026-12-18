import TimeTravelZF.BoundaryMergeSlots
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

variable {f h : Term n}
def dot (i f t c h : Term n) := pair i (pair f (pair t (pair c h)))
def translated (k : Nat) (u h : Term n) := Term.binary (Machine.Trip.slots k) h (count u)
def cap (q : Term n) := Term.unary .pred (Return.credit (fst q))

/-- The cap applies to credit alone. Saved time is unchanged, and each
history entry is shifted by the same map used for ordinary dot positions. -/
def carryEq (k : Nat) (i f t h u : Term n) (enough : Proof Δ (Internal.lower c (cap q))) :
    Proof Δ (.eq (.binary (Machine.Trip.carry k) (dot i f t c h) (limits u q))
      (dot i f t (cap q) (translated k u h))) := by
  let ys : Fin 2 → Term n := Fin.cases (dot i f t c h) (Fin.cases (limits u q) Fin.elim0)
  have src : Proof Δ (.eq (.app (.proj 0) ys) (dot i f t c h)) := .equation (.proj 0 ys)
  have bounds : Proof Δ (.eq (.app (.proj 1) ys) (pair (count u) (cap q))) := .equation (.proj 1 ys)
  have rest := Target.right src
  have tail := Target.right rest
  have info := Target.right tail
  have old := Target.left info
  have new := Target.right bounds
  have cmp := (binaryComp .sub _ _ ys new old).eqTrans
    ((mapTwo .sub (.refl _) enough.symmEq).eqTrans (subBound _ _))
  have hist := binaryComp (Machine.Trip.slots k) _ _ ys (Target.right info) (Target.left bounds)
  exact binaryComp .pairCode _ _ ys (Target.left src)
    (binaryComp .pairCode _ _ ys (Target.left rest)
      (binaryComp .pairCode _ _ ys (Target.left tail)
        (binaryComp .pairCode _ _ ys (takeZero _ _ _ ys cmp new) hist)))

def fullCopy (u : Term n) (hit : Proof Δ (Return.ordinary k b x (dot i f t N h)))
    (paid : Proof Δ (.eq (Return.credit (fst q)) N)) :
    Proof Δ (Return.ordinary k (output k u b q) (image k u x)
      (dot i f t (.unary .pred N) (translated k u h))) := by
  have e : Proof Δ (.eq (cap q) (.unary .pred N)) := mapOne .pred paid
  have le := replaceBound (.refl _) e.symmEq (Transfer.predBound N)
  have moved := (carryEq k i f t h u le).eqTrans
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode e (.refl _)))))
  exact (rightOrdinary u q hit).eqTrans (mapOne .succ moved)

def savedSlot (k : Nat) (u : Term n) (hit : Proof Δ (slot h j y)) :
    Proof Δ (slot (translated k u h) j (image k u y)) :=
  mappedSlot (Machine.Trip.shift k) (count u) hit

def roofCopy (u : Term n) (hit : Proof Δ (Return.ordinary k b x (dot i .one t N h)))
    (paid : Proof Δ (.eq (Return.credit (fst q)) N)) (saved : Proof Δ (slot h j y)) :
    Proof Δ (.conj (.eq (.binary (Machine.roof k) (output k u b q) (image k u x)) .one)
      (.conj (.eq (level k (output k u b q) (image k u x)) i)
        (slot (Return.history (dot i .one t (.unary .pred N) (translated k u h))) j (image k u y)))) := by
  have a := fullCopy u hit paid
  let d := dot i .one t (.unary .pred N) (translated k u h)
  let ys : Fin 1 → Term n := Fin.cases d Fin.elim0
  have rest : Proof Δ (.eq (.app .rightCode ys)
      (pair .one (pair t (pair (.unary .pred N) (translated k u h))))) := pairFields.right _ _
  have hist := Target.right (Target.right (Target.right rest))
  exact .conjIntro (ordinaryRoof a) (.conjIntro (ordinaryLevel a)
    ((mapTwo Lists.lookup hist (.refl _)).eqTrans (savedSlot k u saved)))

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
