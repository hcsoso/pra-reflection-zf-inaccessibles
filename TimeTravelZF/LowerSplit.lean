import TimeTravelZF.SplitTerminal

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Lowering Script.Scan

def splitCell (a b g l r : Term n) := Stock.cellTerm (.numeral 2) (joinCode 4 a b) g l r

def lowerSplit (a b g l r : Term n) :=
  let ga := push a g
  let both := push b ga
  let side := unaryCell 1 (deniedCtx b g) (deniedCtx b ga) r
  cutCell a g (cutCell b ga (terminal a b both) side) l

def lowerSplitIntro {q : Program 3} (cuts : Includes cutRule q)
    (keep : Includes insertedRule q) (stop : Includes splitRule q) {a b g l r : Term n}
    (no : Proof Δ (present g (tagTerm 8 (targetJoin a b))))
    (left : Proof Δ (provesAt q l (deniedCtx a g))) (right : Proof Δ (provesAt q r (deniedCtx b g))) :
    Proof Δ (provesAt q (lowerSplit a b g l r) g) := by
  have tip := terminalIntro stop (presentTail b (presentHead a g)) (presentHead b (push a g))
    (presentTail b (presentTail a no))
  have side := insertedIntro keep (tagTerm 8 b) a g r right
  exact cut cuts (cut cuts tip side) left

def lowerSplitEq (a b g l r : Term n) :
    Proof Δ (.eq (lowered (splitCell a b g l r)) (lowerSplit a b g (lowered l) (lowered r))) := by
  let xs := lowerArgs (splitCell a b g l r)
  have h := lowerFields (Δ := Δ) (.numeral 2) (joinCode 4 a b) g l r
  have arg := (moreEq h.op).eqTrans (tailEq (.numeral 4) (.binary .pairCode a b))
  have u := (unaryComp .leftCode _ xs arg).eqTrans (pairFields.left _ _)
  have v := (unaryComp .rightCode _ xs arg).eqTrans (pairFields.right _ _)
  have ga := binaryComp .nodeCode _ _ xs u h.ctx
  have both := binaryComp .nodeCode _ _ xs v ga
  have nb := fixedEq 8 v
  have tip := buildCell 2 h.op both
    (clashBuild u (binaryComp .nodeCode _ _ xs (fixedEq 8 u) both))
    (clashBuild v (binaryComp .nodeCode _ _ xs nb both))
  have side := buildCell 1 (fixedEq 1 (binaryComp .nodeCode _ _ xs nb h.ctx))
    (binaryComp .nodeCode _ _ xs nb ga) h.right (numeralEquation xs 0)
  have out := buildCell 3 (fixedEq 2 u) h.ctx (buildCell 3 (fixedEq 2 v) ga tip side) h.left
  exact (lowerOpen _).eqTrans (skipLt 1 1 _ h.shape (skipLt 2 0 _ h.shape (takeLt 2 _ h.shape out)))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
