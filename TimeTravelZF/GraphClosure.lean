import TimeTravelZF.GraphIndices

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Grid
open Script.Scan
variable {x y i j k g h a b c d t u v : Term n}

def rel (es x y : Program 2) := Lists.member.apply₂ es (pairCode.apply₂ x y)
def bridge : Program 2 :=
  let i := leftCode.apply₁ (Program.proj (n := 2) 0)
  let j := rightCode.apply₁ (Program.proj (n := 2) 0)
  let k := leftCode.apply₁ (Program.proj (n := 2) 1)
  let es := rightCode.apply₁ (Program.proj (n := 2) 1)
  orP (rel es i j) (andP (rel es i k) (rel es k j))

def retained (h : Proof Δ (mem g (pair i j))) (k : Term n) :
    Proof Δ (passes bridge (pair i j) (pair k g)) := by
  let ys : Fin 2 → Term n := Fin.cases (pair i j) (Fin.cases (pair k g) Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair i j)) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) (pair k g)) := .equation (.proj 1 ys)
  have l := (unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)
  have es := (unaryComp .rightCode _ ys q).eqTrans (pairFields.right _ _)
  exact Orient.selectYes ((binaryComp Lists.member _ _ ys es
    (binaryComp .pairCode _ _ ys l r)).eqTrans h) (oneEq ys)

def base : Program 1 := rightCode.apply₁ (.proj 0)
def step : Program 3 := (Diagram.select bridge).apply₂ (leftCode.apply₁ (.proj 2))
  (pairCode.apply₂ (.proj 0) (.proj 1))
def stages (d g k : Term n) := Term.binary (.recNat base step) k (pair d g)

def start (d g : Term n) : Proof Δ (.eq (stages d g .zero) g) := by
  let ys : Fin 1 → Term n := Fin.cases (pair d g) Fin.elim0
  exact (recBase (pair d g) base step).eqTrans
    ((unaryComp .rightCode (.proj 0) ys (.equation (.proj 0 ys))).eqTrans (pairFields.right _ _))

def advance (d g k : Term n) :
    Proof Δ (.eq (stages d g (.unary .succ k))
      (address bridge d (pair k (stages d g k)))) := by
  let ys := input k (stages d g k) (pair d g)
  have width := (unaryComp (Δ := Δ) .leftCode (.proj 2) ys
    (.equation (.proj 2 ys))).eqTrans (pairFields.left d g)
  exact (recStep k (pair d g) base step).eqTrans
    (binaryComp (Diagram.select bridge) _ _ ys width (binaryComp .pairCode (.proj 0) (.proj 1)
      ys (.equation (.proj 0 ys)) (.equation (.proj 1 ys))))

def invariant (d g i j k : Term n) :=
  Formula.conj (Internal.lower d (.unary .succ i))
    (.conj (Internal.lower d (.unary .succ j)) (mem (stages d g k) (pair i j)))

def preserve (d g i j k : Term n) (h : Proof Δ (invariant d g i j k)) :
    Proof Δ (invariant d g i j (.unary .succ k)) := by
  have l := Proof.conjLeft h
  have r := Proof.conjLeft (Proof.conjRight h)
  have old := Proof.conjRight (Proof.conjRight h)
  exact .conjIntro l (.conjIntro r (changeMem (advance d g k) (edge l r (retained old k))))

def through (l : Proof Δ (Internal.lower d (.unary .succ i)))
    (r : Proof Δ (Internal.lower d (.unary .succ j))) (h : Proof Δ (mem g (pair i j)))
    (k : Term n) : Proof Δ (mem (stages d g k) (pair i j)) := by
  let A := invariant (rise d) (rise g) (rise i) (rise j) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,invariant,Internal.lower,mem,stages,pair,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact .conjIntro l (.conjIntro r (changeMem (start d g) h))
    · simp only [A,invariant,Internal.lower,mem,stages,pair,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_unary,Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (preserve (rise d) (rise g) (rise i) (rise j) (.var 0) (.logical (.premise .zero)))
  have out : Proof Δ (invariant d g i j k) := by
    simpa only [A,invariant,Internal.lower,mem,stages,pair,Formula.instantiate,Formula.subst,
      Term.subst_binary,Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      using Proof.allElim k all
  exact .conjRight (.conjRight out)

def closeEq (d g : Term n) :
    Proof Δ (.eq (.binary Diagram.closeEdges d g) (stages d g d)) := by
  let ys : Fin 2 → Term n := Fin.cases d (Fin.cases g Fin.elim0)
  exact binaryComp (.recNat base step) (.proj 0) _ ys (.equation (.proj 0 ys))
    (binaryComp .pairCode (.proj 0) (.proj 1) ys (.equation (.proj 0 ys)) (.equation (.proj 1 ys)))

end TreeScan.Travel.Grid

end TimeTravelZF.Aux.Replay.Numeric.Internal
