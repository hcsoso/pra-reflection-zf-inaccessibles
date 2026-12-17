import TimeTravelZF.InaccessibleInduction
import TimeTravelZF.BatchLaw
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

variable (seed : Program 1) (advance : Program 3)

def state (N t : Term n) := Term.binary (Machine.replay seed advance) t N

def empty (b : Term n) :
    Proof Δ (.eq (state seed advance (.unary .succ b) .zero)
      (.unary .succ (.unary seed (.unary .succ b)))) := by
  let xs : Fin 1 → Term n := Fin.cases (.unary .succ b) Fin.elim0
  refine (foldNil (Machine.base seed) advance (.unary .succ b)).eqTrans ?_
  exact takeSucc (.proj 0) (constNat 1 0) (Program.succ.apply₁ seed) xs
    (i := b) (.equation (.proj 0 xs)) (unaryComp .succ seed xs (.refl _))

def push (N x t : Term n) :
    Proof Δ (.eq (state seed advance N (.binary .nodeCode x t))
      (.ternary advance x (state seed advance N t) N)) :=
  foldCons (Machine.base seed) advance x t N

def live (N t : Term n) := (Formula.eq (state seed advance N t) .zero).neg

def accept (ok : Proof Δ (live seed advance N t)) :
    Proof Δ (.eq (.binary (Machine.test seed advance) N t) .one) := by
  let xs : Fin 2 → Term n := Fin.cases N (Fin.cases t Fin.elim0)
  let r := Machine.replay seed advance
  have eq : Proof Δ (.eq (.app (r.apply₂ (.proj 1) (.proj 0)) xs) (state seed advance N t)) :=
    binaryComp r (.proj 1) (.proj 0) xs (.equation (.proj 1 xs)) (.equation (.proj 0 xs))
  exact takeSucc _ (constNat 2 0) (constNat 2 1) xs
    (eq.eqTrans (.impElim (zeroCases _) ok)) (numeralEquation xs 1)

def failed (bad : Proof Δ (.eq (state seed advance N t) .zero)) :
    Proof Δ (.eq (.binary (Machine.test seed advance) N t) .zero) := by
  let xs : Fin 2 → Term n := Fin.cases N (Fin.cases t Fin.elim0)
  let r := Machine.replay seed advance
  have eq : Proof Δ (.eq (.app (r.apply₂ (.proj 1) (.proj 0)) xs) (state seed advance N t)) :=
    binaryComp r (.proj 1) (.proj 0) xs (.equation (.proj 1 xs)) (.equation (.proj 0 xs))
  exact takeZero _ (constNat 2 0) (constNat 2 1) xs (eq.eqTrans bad) (numeralEquation xs 0)

def Absorbs (op : Program 3) :=
  ∀ {n : Nat} {Δ : List (Formula n)} (x N : Term n),
    Proof Δ (.eq (.ternary op x .zero N) .zero)

def absorbIf (other : Program 3) :
    Absorbs (ifZero.apply₃ (.proj 1) (constNat 3 0) other) := by
  intro n Δ x N
  let xs : Fin 3 → Term n := Fin.cases x (Fin.cases .zero (Fin.cases N Fin.elim0))
  exact takeZero (.proj 1) _ other xs (.equation (.proj 1 xs)) (numeralEquation xs 0)

def absorbChoose (d r t : Program 3) : Absorbs (Machine.choose d r t) := by
  unfold Machine.choose
  exact absorbIf _

def deadNext (absorb : Absorbs advance) (x : Term n)
    (bad : Proof Δ (.eq (state seed advance N t) .zero)) :
    Proof Δ (.eq (state seed advance N (.binary .nodeCode x t)) .zero) :=
  (push seed advance N x t).eqTrans ((mapThree advance (.refl _) bad (.refl _)).eqTrans
    (absorb x N))

end TimeTravelZF.Inaccessible.Deduction
