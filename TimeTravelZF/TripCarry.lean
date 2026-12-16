import TimeTravelZF.TripShift

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel
open Script.Scan Arithmetic.Program.Batch
variable {s N x z y t j a b c d u v w : Term n}
variable {xs : Fin 3 → Term n} {p q r : Program 3}

def copy (a k cap : Term n) := Term.binary carryDot a (pair k cap)
def clipped (c cap : Term n) := Term.ternary .ifZero (.binary .sub cap c) cap c
def dot (flag tick amount hist : Term n) := pair flag (pair tick (pair amount hist))

def copyEq (a k cap : Term n) : Proof Δ (.eq (copy a k cap)
    (dot (fst a) (stamp a) (clipped (credit a) cap) (shift (history a) k))) := by
  let ys : Fin 2 → Term n := Fin.cases a (Fin.cases (pair k cap) Fin.elim0)
  have h : Proof Δ (.eq (.app (.proj 0) ys) a) := .equation (.proj 0 ys)
  have p : Proof Δ (.eq (.app (.proj 1) ys) (pair k cap)) := .equation (.proj 1 ys)
  have offset := (unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)
  have top := (unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)
  have tail := unaryComp .rightCode _ ys h
  have info := unaryComp .rightCode _ ys tail
  have old := unaryComp .leftCode _ ys info
  have cut := ternaryComp .ifZero _ _ _ ys (binaryComp .sub _ _ ys top old) top old
  have hist := binaryComp shiftSlots _ _ ys (unaryComp .rightCode _ ys info) offset
  exact binaryComp .pairCode _ _ ys (unaryComp .leftCode _ ys h)
    (binaryComp .pairCode _ _ ys (unaryComp .leftCode _ ys tail) (binaryComp .pairCode _ _ ys cut hist))

structure Carried (Δ : List (Formula n)) (a k cap : Term n) where
  flag : Proof Δ (.eq (fst (copy a k cap)) (fst a))
  time : Proof Δ (.eq (stamp (copy a k cap)) (stamp a))
  amount : Proof Δ (.eq (credit (copy a k cap)) (clipped (credit a) cap))
  hist : Proof Δ (.eq (history (copy a k cap)) (shift (history a) k))

def carried (a k cap : Term n) : Carried Δ a k cap := by
  have h := copyEq (Δ := Δ) a k cap
  have tail := (mapOne .rightCode h).eqTrans (pairFields.right _ _)
  have info := (mapOne .rightCode tail).eqTrans (pairFields.right _ _)
  exact ⟨(mapOne .leftCode h).eqTrans (pairFields.left _ _),
    (mapOne .leftCode tail).eqTrans (pairFields.left _ _),
    (mapOne .leftCode info).eqTrans (pairFields.left _ _),
    (mapOne .rightCode info).eqTrans (pairFields.right _ _)⟩

def Marker.carry (h : Marker Δ y j a d) (k cap : Term n) :
    Marker Δ (plus k y) j (copy a k cap) (copy d k cap) := by
  have key := carried (Δ := Δ) a k cap
  have mark := carried (Δ := Δ) d k cap
  have shifted := shiftedHistory (Δ := Δ) (history a) y k
  have sizeEq := (mapOne Lists.size key.hist).eqTrans (Proof.conjLeft shifted)
  have endEq := (mapTwo shiftSlots h.last (.refl k)).eqTrans (Proof.conjRight shifted)
  exact ⟨key.flag.eqTrans h.keyRoof,mark.flag.eqTrans h.markRoof,sizeEq.eqTrans h.length,
    mark.hist.eqTrans (endEq.eqTrans (mapTwo Batch.extend (.refl _) key.hist.symmEq))⟩

end TreeScan.Travel

end TimeTravelZF.Aux.Replay.Numeric.Internal
