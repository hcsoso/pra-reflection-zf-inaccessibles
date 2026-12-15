import TimeTravelZF.PairPrograms

/-! Evaluation rules for composing finite arithmetic programs. -/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program
open Stopping

variable {m : Nat}

theorem app₁ (f : Program 1) (x : Program m) (ρ : Fin m → Nat) :
    (f.apply₁ x).eval ρ = f.eval (Fin.cases (x.eval ρ) Fin.elim0) := rfl

theorem app₂ (f : Program 2) (x y : Program m) (ρ : Fin m → Nat) :
    (f.apply₂ x y).eval ρ = f.eval (two (x.eval ρ) (y.eval ρ)) := rfl

theorem app₃ (f : Program 3) (x y z : Program m) (ρ : Fin m → Nat) :
    (f.apply₃ x y z).eval ρ = f.eval (three (x.eval ρ) (y.eval ρ) (z.eval ρ)) := rfl

theorem project (i : Fin m) (ρ : Fin m → Nat) : (proj i).eval ρ = ρ i := rfl

theorem first₂ (i j : Nat) : two i j 0 = i := rfl
theorem last₂ (i j : Nat) : two i j 1 = j := rfl
theorem first₃ (i j k : Nat) : three i j k 0 = i := rfl
theorem second₃ (i j k : Nat) : three i j k 1 = j := rfl
theorem last₃ (i j k : Nat) : three i j k 2 = k := rfl

/-- Use for small constructor tags. Larger constants can be constructed by pairing. -/
def constNat (m : Nat) : Nat → Program m
  | 0 => .zero m
  | j + 1 => succ.apply₁ (constNat m j)

theorem eval_constNat (j : Nat) (ρ : Fin m → Nat) : (constNat m j).eval ρ = j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg Nat.succ ih

end TimeTravelZF.Arithmetic.Program
