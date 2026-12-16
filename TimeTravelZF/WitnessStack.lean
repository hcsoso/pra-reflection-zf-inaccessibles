import TimeTravelZF.SourceOperands

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan

/-- A certificate constructor receives the whole source frame and the
ordered child certificates. Missing operands are represented by zero. -/
def witnessCell (k : Nat) (make : Program 3) : Program 2 :=
  let a := Source.firstP
  let b := Lowering.tagP Source.tailP
  let out := make.apply₃ (.proj 0) (if k = 0 then .zero 2 else a)
    (if k = 2 then b else .zero 2)
  let rest := match k with
    | 0 => Source.stackP
    | 2 => Lowering.bodyP Source.tailP
    | _ => Source.tailP
  nodeCode.apply₂ out rest

def witnessBranches (make : Nat → Program 3) (j : Nat) := witnessCell (premiseCount j) (make j)

def witnessPops (g : Program 3) (k : Nat) (lt : k ≤ 2) : Pops (witnessCell k g) k := by
  intro m Γ f a
  let xs : Fin 2 → Term m := Fin.cases f (Fin.cases a Fin.elim0)
  have arg : Proof Γ (.eq (.app (.proj 1) xs) a) := .equation (.proj 1 xs)
  match k with
  | 0 => exact outputNode (binaryComp .nodeCode (g.apply₃ (.proj 0) (.zero 2) (.zero 2))
      (.proj 1) xs (.refl _) arg)
  | 1 => exact onePop (g.apply₃ (.proj 0) Source.firstP (.zero 2)) f a
  | 2 => exact twoPops (g.apply₃ (.proj 0) Source.firstP (Lowering.tagP Source.tailP)) f a
  | _+3 => exact False.elim (by omega)

def witnessValue (g : Program 3) (k : Nat) (f a : Term n) :=
  Term.ternary g f (if k = 0 then .zero else hd a) (if k = 2 then hd (tl a) else .zero)

def witnessEq (g : Program 3) (k : Nat) (lt : k ≤ 2) (f a : Term n) :
    Proof Δ (.eq (outputs (witnessCell k g) f a) (witnessValue g k f a)) := by
  let xs : Fin 2 → Term n := Fin.cases f (Fin.cases a Fin.elim0)
  have x : Proof Δ (.eq (.app (.proj 0) xs) f) := .equation (.proj 0 xs)
  have y : Proof Δ (.eq (.app (.proj 1) xs) a) := .equation (.proj 1 xs)
  have z : Proof Δ (.eq (.app (.zero 2) xs) .zero) := .equation (.zero xs)
  match k with
  | 0 => exact outputEq (v := Source.stackP) (ternaryComp g _ _ _ xs x z z)
  | 1 => exact outputEq (v := Source.tailP) (ternaryComp g _ _ _ xs x (firstEq y) z)
  | 2 =>
    exact outputEq (v := Lowering.bodyP Source.tailP)
        (ternaryComp g _ _ _ xs x (firstEq y) (firstEq (moreEq y)))
  | _+3 => exact False.elim (by omega)

theorem countBound (j : Nat) : premiseCount j ≤ 2 := by
  unfold premiseCount
  split <;> decide

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
