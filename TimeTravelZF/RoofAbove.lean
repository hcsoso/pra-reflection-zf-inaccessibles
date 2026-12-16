import TimeTravelZF.RoofEdges

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

def downBirth (N : Term n)
    (l : Proof Δ (Internal.lower (.unary .succ (count s)) (.unary .succ i)))
    (r : Proof Δ (Internal.lower (.unary .succ (count s)) (.unary .succ j)))
    (p : Proof Δ (mem (cat (below s) (added s t)) (pair i j))) :
    Proof Δ (mem (below (born N s t)) (pair i j)) := by
  have rest := (mapOne .rightCode (board (Δ := Δ) N s t)).eqTrans (pairFields.right _ _)
  have graph := ((mapOne .leftCode rest).eqTrans (pairFields.left _ _)).eqTrans (updateEq s t)
  exact changeMem (mapOne .rightCode graph) (downKeep _ l r p)

def roofAbove (N : Term n) (h : Proof Δ (Internal.lower (count s) (.unary .succ x))) :
    Proof Δ (mem (below (roof N s)) (pair x (count s))) :=
  downBirth N (withinNext h) (withinSelf _)
    (catRight _ (changeMem (roofEdges s) (columnMem _ (indexMem h))))

def insertAbove (N : Term n) (h : Proof Δ (Internal.lower (count s) (.unary .succ x))) :
    Proof Δ (mem (below (born N s (.unary .succ x))) (pair x (count s))) :=
  downBirth N (withinNext h) (withinSelf _)
    (catRight _ (changeMem (insertEdges s x) (memHead _ _)))

def insertBelow (N : Term n) (h : Proof Δ (slot (dots s) i a))
    (flag : Proof Δ (.eq (fst a) .one)) (e : Proof Δ (mem (below s) (pair x i))) :
    Proof Δ (mem (below (born N s (.unary .succ x))) (pair (count s) i)) :=
  downBirth N (withinSelf _) (withinNext (inside h))
    (catRight _ (changeMem (insertEdges s x) (memTail _ (rowMem _ (ceiling h flag e)))))

def preserveEdge (N t : Term n) (l : Proof Δ (Internal.lower (count s) (.unary .succ i)))
    (r : Proof Δ (Internal.lower (count s) (.unary .succ j)))
    (p : Proof Δ (mem (below s) (pair i j))) :
    Proof Δ (mem (below (born N s t)) (pair i j)) :=
  downBirth N (withinNext l) (withinNext r) (catLeft _ p)

def roofCeiling (N : Term n) (h : Proof Δ (Internal.lower (count s) (.unary .succ x))) :
    Proof Δ (nonzeroTerm (ceilingsAt (roof N s) x)) :=
  inhabited (ceiling (newSlot N s .zero) (freshFlag N s) (roofAbove N h))

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
