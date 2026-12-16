import TimeTravelZF.AlignSlots

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Align
open Script.Scan ZF.Bisimulation
open TreeScan.Compare (aligned)

variable {s t : Program 2} {x y a b u v i j d k r w : Term n}

open Source.Schema (prepend offset selectP relationP)

def Ignores (s : Program 2) := ∀ {m : Nat} {Γ : List (Formula m)} (i a b : Term m),
  Proof Γ (.eq (.binary s i a) (.binary s i b))

def offsetEq (m : Nat) (i a : Term n) :
    Proof Δ (.eq (.binary (offset m) i a) (.binary .add i (.numeral m))) := by
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases a Fin.elim0)
  exact binaryComp .add (.proj 0) _ xs (.equation (.proj 0 xs)) (numeralEquation xs m)

def prependEq (m : Nat) (s : Program 2) (i a : Term n) :
    Proof Δ (.eq (.binary (prepend m s) i a)
      (.ternary .ifZero i (.numeral m) (.binary s (.unary .pred i) a))) := by
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases a Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  exact ternaryComp .ifZero _ _ _ xs e (numeralEquation xs m)
    (binaryComp s _ (.proj 1) xs (unaryComp .pred _ xs e) (.equation (.proj 1 xs)))

def offsetIgnores (m : Nat) : Ignores (offset m) :=
  fun i a b => (offsetEq m i a).eqTrans (offsetEq m i b).symmEq

def prependIgnores (m : Nat) (h : Ignores s) : Ignores (prepend m s) :=
  fun i a b => (prependEq m s i a).eqTrans
    ((mapThree .ifZero (.refl _) (.refl _) (h _ a b)).eqTrans (prependEq m s i b).symmEq)

def prependTail (m l : Nat) (h : Ignores s) : Tail (prepend m s) (prepend l s) :=
  fun i a b => ((prependEq m s (.unary .succ i) a).eqTrans (succBranch _ _ _)).eqTrans
    ((h _ a b).eqTrans ((prependEq l s (.unary .succ i) b).eqTrans (succBranch _ _ _)).symmEq)

def selectTail (m l r : Nat) : Tail (selectP m r) (selectP l r) :=
  prependTail m l (offsetIgnores r)

def relationTail (m l j r : Nat) : Tail (relationP m j r) (relationP l j r) :=
  prependTail m l (prependIgnores j (offsetIgnores r))

def prependHead (s : Program 2) (m l : Nat) (order : (m = 1 ∧ l = 0) ∨ (m = 0 ∧ l = 1))
    (u v : Term n) : Proof Δ (head (prepend m s) (prepend l s) .one .zero u v) := by
  have p := ((prependEq (Δ := Δ) m s .zero u).eqTrans (zeroBranch _ _)).symmEq
  have q := ((prependEq (Δ := Δ) l s .zero v).eqTrans (zeroBranch _ _)).symmEq
  by_cases e : m = 1
  · have f : l = 0 := by omega
    subst m l
    exact direct p q
  · have f : m = 0 := by omega
    have g : l = 1 := by omega
    subst m l
    exact reverse p q

end TreeScan.Align
end TimeTravelZF.Aux.Replay.Numeric.Internal
