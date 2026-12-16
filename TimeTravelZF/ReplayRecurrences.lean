import TimeTravelZF.MinimumStackProgram

/-! Open equations for the three variable-length lists used by the dispatcher. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)} (i x : Term n)

def binaryComp {k : Nat} (f : Program 2) (p q : Program k) (args : Fin k → Term n)
    {a b : Term n} (ha : Proof Δ (.eq (.app p args) a)) (hb : Proof Δ (.eq (.app q args) b)) :
    Proof Δ (.eq (.app (f.apply₂ p q) args) (.binary f a b)) := by
  let ps : Arguments k 2 := .cons p (.cons q .nil)
  refine Proof.replaceArgs (f := f) (xs := argumentTerms args ps)
    (ys := Fin.cases a (Fin.cases b Fin.elim0)) (.equation (.comp _ ps args)) ?_
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j
  · exact ha
  · exact hb

def recBase (b : Program 1) (s : Program 3) :
    Proof Δ (.eq (.binary (.recNat b s) .zero x) (.unary b x)) := by
  let args : Fin 1 → Term n := Fin.cases x Fin.elim0
  exact .equation (.recZero b s args)

def recStep (b : Program 1) (s : Program 3) :
    Proof Δ (.eq (.binary (.recNat b s) (.unary .succ i) x)
      (.ternary s i (.binary (.recNat b s) i x) x)) := by
  let args : Fin 1 → Term n := Fin.cases x Fin.elim0
  exact .equation (.recSucc b s args i)

def stackZero : Proof Δ (.eq (.binary MinPlan.stackCode .zero x) (.unary MinPlan.initial x)) :=
  recBase x MinPlan.initial MinPlan.push

def stackNext : Proof Δ (.eq (.binary MinPlan.stackCode (.unary .succ i) x)
    (.ternary MinPlan.push i (.binary MinPlan.stackCode i x) x)) :=
  recStep i x MinPlan.initial MinPlan.push

def nilBase (step : Program 3) :
    Proof Δ (.eq (.binary (.recNat (.zero 1) step) .zero x) .zero) := by
  let args : Fin 1 → Term n := Fin.cases x Fin.elim0
  exact Proof.eqTrans (.equation (.recZero (.zero 1) step args)) (.equation (.zero args))

def copiesZero : Proof Δ (.eq (.binary RegularPlan.copies .zero x) .zero) :=
  nilBase x (Plans.cons (.proj 2) (.proj 1))

def trailZero : Proof Δ (.eq (.binary trailCode .zero x) .zero) := nilBase x trailStep

def copiesNext : Proof Δ (.eq (.binary RegularPlan.copies (.unary .succ i) x)
    (.binary .nodeCode x (.binary RegularPlan.copies i x))) := by
  let args : Fin 1 → Term n := Fin.cases x Fin.elim0
  let zs : Fin 3 → Term n := Fin.cases i (Fin.cases (.binary RegularPlan.copies i x) args)
  refine Proof.eqTrans (.equation (.recSucc (.zero 1) (Plans.cons (.proj 2) (.proj 1)) args i)) ?_
  exact binaryComp .nodeCode (.proj 2) (.proj 1) zs (.equation (.proj 2 zs)) (.equation (.proj 1 zs))

def trailNext : Proof Δ (.eq (.binary trailCode (.unary .succ i) x)
    (.binary .nodeCode (.binary .add x i) (.binary trailCode i x))) := by
  let args : Fin 1 → Term n := Fin.cases x Fin.elim0
  let zs : Fin 3 → Term n := Fin.cases i (Fin.cases (.binary trailCode i x) args)
  refine Proof.eqTrans (.equation (.recSucc (.zero 1) trailStep args i)) ?_
  refine binaryComp .nodeCode (Program.add.apply₂ (.proj 2) (.proj 0)) (.proj 1) zs ?_
    (.equation (.proj 1 zs))
  exact binaryComp .add (.proj 2) (.proj 0) zs (.equation (.proj 2 zs)) (.equation (.proj 0 zs))

end TimeTravelZF.Aux.Replay.Numeric
