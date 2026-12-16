import TimeTravelZF.SourceDeductions

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan

/-- The outer node stores the pair of child addresses in its second field.
Move the successor across the inner pair before combining the two gaps. -/
def descend {i p j u v : Term n}
    (outer : Proof Δ (.eq i (.binary .add u (.unary .succ p))))
    (inner : Proof Δ (.eq (.unary .succ p) (.binary .add v (.unary .succ j)))) :
    Proof Δ (.eq i (.binary .add (.binary .add u v) (.unary .succ j))) :=
  outer.eqTrans ((mapTwo .add (.refl u) inner).eqTrans (addAssoc _ _ _).symmEq)

def readBelow (f : Program 2) {i j d : Term n}
    (e : Proof Δ (.eq i (.binary .add d (.unary .succ j)))) :
    Proof Δ (.eq (.ternary .readTable i (.unary (table f) i) j) (.unary (course f) j)) := by
  let g := Unary.liftStep f
  have dist := (mapTwo .sub e (.refl (.unary .succ j))).eqTrans (cancelAdd _ _)
  have back := (mapTwo .sub (e.eqTrans (addComm _ _)) dist).eqTrans (cancelAdd _ _)
  have t := (pairFields.backTable (Δ := Δ) g i (.binary .sub i (.unary .succ j)) .zero).eqTrans
    ((mapTwo (paramTable g) back (.refl .zero)).eqTrans (tableSucc g j .zero))
  exact (mapThree .readTable (.refl _) (Unary.tableLift f _) (.refl _)).eqTrans
    ((readOpen _ _ _).eqTrans ((mapOne headP t).eqTrans ((pairFields.headNode _ _).eqTrans
      (Unary.courseFromTable f j (Unary.tableLift f j)).symmEq)))

def node (h l r : Term n) := Term.binary .nodeCode h (.binary .pairCode l r)

def leftRead (f : Program 2) (h l r : Term n) :
    let i := node h l r
    Proof Δ (.eq (.ternary .readTable i (.unary (table f) i) l) (.unary (course f) l)) :=
  readBelow f (descend (nodeRightGap h _) ((nodeEq l r).symmEq.eqTrans (nodeGap l r)))

def rightRead (f : Program 2) (h l r : Term n) :
    let i := node h l r
    Proof Δ (.eq (.ternary .readTable i (.unary (table f) i) r) (.unary (course f) r)) :=
  readBelow f (descend (nodeRightGap h _) ((nodeEq l r).symmEq.eqTrans (nodeRightGap l r)))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
