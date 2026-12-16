import TimeTravelZF.GraphArrows

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

def columnOp : Program 2 := pairCode.apply₂ (.proj 0) (.proj 1)
def column (g i : Term n) := mapped columnOp g i

def columnCons (x g i : Term n) :
    Proof Δ (.eq (column (push x g) i) (push (pair x i) (column g i))) := by
  let ys : Fin 2 → Term n := Fin.cases x (Fin.cases i Fin.elim0)
  exact (mappedCons columnOp x g i).eqTrans (mapTwo .nodeCode
    (binaryComp .pairCode (.proj 0) (.proj 1) ys (.equation (.proj 0 ys))
      (.equation (.proj 1 ys))) (.refl _))

def columnLaw : Law where
  claim g i j := .imp (mem g j) (mem (column g i) (pair j i))
  free _ _ _ := .imp (.eq _ _) (.eq _ _)
  subst := by intros; simp only [mem,column,mapped,pair,Formula.subst,Term.subst_binary,Term.subst_one]

def columnRules : columnLaw.Rules where
  nil _ j := .impIntro (.absurd (.impElim (nilFalse j) assumeEq))
  cons := by
    intro m Γ x g i j ih
    refine .impIntro (changeMem (columnCons x g i) ?_)
    refine splitMem (x := x) (g := g) (a := j) assumeEq (.impIntro ?_) (.impIntro ?_)
    · exact (mapTwo Lists.member (.refl _) (mapTwo .pairCode
        (Proof.symmEq assumeEq) (.refl i))).eqTrans (memHead _ _)
    · exact memTail _ (.impElim (PRA.under _ (PRA.under _ ih)) assumeEq)

def columnMem (i : Term n) (ok : Proof Δ (mem g j)) : Proof Δ (mem (column g i) (pair j i)) :=
  .impElim (columnLaw.prove columnRules g i j) ok

def added (s t : Term n) := Term.ternary Diagram.birthEdges (dots s) (below s) t

def roofEdges (s : Term n) :
    Proof Δ (.eq (added s .zero) (column (indices (count s)) (count s))) := by
  let ys := input (dots s) (below s) .zero
  have ds : Proof Δ (.eq (.app (.proj 0) ys) (dots s)) := .equation (.proj 0 ys)
  have sizeEq := unaryComp Lists.size _ ys ds
  exact takeZero (.proj 2) _ _ ys (.equation (.proj 2 ys))
    (binaryComp Diagram.intoSlot _ _ ys (unaryComp Lists.indices _ ys sizeEq) sizeEq)

def insertEdges (s x : Term n) :
    Proof Δ (.eq (added s (.unary .succ x))
      (push (pair x (count s)) (row (ceilingsAt s x) (count s)))) := by
  let ys := input (dots s) (below s) (.unary .succ x)
  have ds : Proof Δ (.eq (.app (.proj 0) ys) (dots s)) := .equation (.proj 0 ys)
  have down : Proof Δ (.eq (.app (.proj 1) ys) (below s)) := .equation (.proj 1 ys)
  have base : Proof Δ (.eq (.app (.proj 2) ys) (.unary .succ x)) := .equation (.proj 2 ys)
  have a := (unaryComp .pred _ ys base).eqTrans (predSucc _)
  have len := unaryComp Lists.size _ ys ds
  exact takeSucc _ _ _ ys base (binaryComp .nodeCode _ _ ys
    (binaryComp .pairCode _ _ ys a len)
    (binaryComp Diagram.fromSlot _ _ ys (ternaryComp ceilings _ _ _ ys ds down a) len))

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
