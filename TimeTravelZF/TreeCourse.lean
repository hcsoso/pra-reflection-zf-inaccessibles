import TimeTravelZF.ChildRead

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan

/-- Zero is the absent child. The rule sees the entire address and both
previously computed results, even when the children coincide. -/
def step (rule : Program 3) : Program 2 :=
  let x : Program 2 := .proj 0
  let children := headP.apply₁ x
  let read := fun (p : Program 1) => readTable.apply₃ x (.proj 1) (p.apply₁ children)
  ifZero.apply₃ x (.zero 2) (rule.apply₃ x (read .leftCode) (read .rightCode))

def scan (rule : Program 3) := course (step rule)

def empty (rule : Program 3) : Proof Δ (.eq (.unary (scan rule) .zero) .zero) := by
  let xs : Fin 2 → Term n := Fin.cases .zero (Fin.cases (.unary (table (step rule)) .zero) Fin.elim0)
  refine (Unary.courseEq (step rule) .zero).eqTrans ?_
  unfold step
  exact takeZero (.proj 0) (.zero 2) _ xs (.equation (.proj 0 xs)) (.equation (.zero xs))

def unfoldNode (rule : Program 3) (h l r : Term n) :
    let i := node h l r
    Proof Δ (.eq (.unary (scan rule) i)
      (.ternary rule i (.unary (scan rule) l) (.unary (scan rule) r))) := by
  let i := node h l r
  let f := step rule
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (.unary (table f) i) Fin.elim0)
  have x : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have children := (unaryComp headP _ xs x).eqTrans (pairFields.headNode h (.binary .pairCode l r))
  have left := (unaryComp .leftCode _ xs children).eqTrans (pairFields.left l r)
  have right := (unaryComp .rightCode _ xs children).eqTrans (pairFields.right l r)
  have a := (ternaryComp .readTable _ (.proj 1) _ xs x (.equation (.proj 1 xs)) left).eqTrans
    (leftRead f h l r)
  have b := (ternaryComp .readTable _ (.proj 1) _ xs x (.equation (.proj 1 xs)) right).eqTrans
    (rightRead f h l r)
  refine (Unary.courseEq (step rule) i).eqTrans ?_
  unfold step
  exact takeSucc (.proj 0) (.zero 2) _ xs (x.eqTrans (nodeEq _ _))
    (ternaryComp rule _ _ _ xs x a b)

def leaf (rule : Program 3) (h : Term n) :
    let i := node h .zero .zero
    Proof Δ (.eq (.unary (scan rule) i) (.ternary rule i .zero .zero)) :=
  (unfoldNode rule h .zero .zero).eqTrans (mapThree rule (.refl _) (empty rule) (empty rule))

def cell (rule : Program 3) (s u g l r : Term n) :
    let i := Stock.cellTerm s u g l r
    Proof Δ (.eq (.unary (scan rule) i)
      (.ternary rule i (.unary (scan rule) l) (.unary (scan rule) r))) :=
  unfoldNode rule _ _ _

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
