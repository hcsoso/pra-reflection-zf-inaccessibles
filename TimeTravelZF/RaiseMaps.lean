import TimeTravelZF.RaiseScope

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Raise
open Script.Scan Rename Program.Schema

variable {s : Program 2} {m : Nat} {x y a b d : Term n}

def pad (x : Term n) (m : Nat) :
    Proof Δ (Internal.lower (plus x m) (.numeral m)) :=
  fitOfGap (addComm (.numeral m) x)

def numeralLe (i m : Nat) (h : i ≤ m) :
    Proof Δ (Internal.lower (.numeral m) (.numeral i)) := by
  have e := numeralSum (Δ := Δ) i (m-i)
  rw [Nat.add_sub_of_le h] at e
  exact fitOfGap e

def choiceBound (x : Term n) (l : Proof Δ (Internal.lower d a)) (r : Proof Δ (Internal.lower d b)) :
    Proof Δ (Internal.lower d (.ternary .ifZero x a b)) := by
  refine casesOf (P := .eq x .zero) (Q := .eq x (.unary .succ (.unary .pred x))) (zeroCases x) ?_ ?_
  · have e : Proof (.eq x .zero :: Δ) (.eq x .zero) := assumeEq
    exact replaceBound (.refl _) ((mapThree .ifZero e
      (.refl a) (.refl b)).eqTrans (zeroBranch _ _)).symmEq (PRA.under _ l)
  · have e : Proof (.eq x (.unary .succ (.unary .pred x)) :: Δ)
        (.eq x (.unary .succ (.unary .pred x))) := assumeEq
    exact replaceBound (.refl _) ((mapThree .ifZero e (.refl a) (.refl b)).eqTrans
      (succBranch _ _ _)).symmEq (PRA.under _ r)

def sepBound : Bound sepIndex 2 := by
  intro n Γ x b
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases b Fin.elim0)
  have u : Proof Γ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have e := ternaryComp .ifZero _ (.zero 2) _ xs u (.equation (.zero xs))
    (binaryComp .add _ _ xs u (numeralEquation xs 2))
  exact replaceBound (.refl _) e.symmEq
    (choiceBound x (fitOfGap (zeroAdd _)) (withinSelf _))

def repBound (i j m : Nat) (hi : i ≤ m) (hj : j ≤ m) : Bound (repIndex i j m) m := by
  intro n Γ x b
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases b Fin.elim0)
  have u : Proof Γ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have v := ternaryComp .ifZero _ _ _ xs (unaryComp .pred _ _ u) (numeralEquation xs j)
    (binaryComp .add _ _ xs u (numeralEquation xs m))
  have e := ternaryComp .ifZero _ _ _ xs u (numeralEquation xs i) v
  have cap := pad (Δ := Γ) x m
  exact replaceBound (.refl _) e.symmEq (choiceBound x (extendBound cap (numeralLe _ _ hi))
    (choiceBound _ (extendBound cap (numeralLe _ _ hj)) (withinSelf _)))

def bump (x : Term n) : Nat → Term n
  | 0 => x
  | j+1 => .unary .succ (bump x j)

def addBump (x : Term n) : (m : Nat) → Proof Δ (.eq (plus x m) (bump x m))
  | 0 => addZero _
  | m+1 => (addSucc x (.numeral m)).eqTrans (mapOne .succ (addBump x m))

def matrixScope (h : Bound s m) (ok : Proof Δ (fitsAt d a)) :
    Proof Δ (fitsAt (bump d m) (.unary (matrix s) a)) := by
  let xs : Fin 1 → Term n := Fin.cases a Fin.elim0
  have e := binaryComp (Δ := Δ) (formulaRename s) (.proj 0) _ xs
    (.equation (.proj 0 xs)) (numeralEquation xs 0)
  exact liveEq (mapTwo scopedZF (addBump _ _) e.symmEq) (scope h .zero ok)

end TreeScan.Raise
end TimeTravelZF.Aux.Replay.Numeric.Internal
