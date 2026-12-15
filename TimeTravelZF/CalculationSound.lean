import TimeTravelZF.AuxRules

/-! Check the finite equation certificates against the number assignment
used by the signed clauses. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open Signed.Term

theorem Calculation.sound {Γ : Ctx} {a b : Num} (c : Calculation Γ a b)
    (ρ : List Nat) (h : ∀ i j, F.numEq i j ∈ Γ → i.eval ρ = j.eval ρ) :
    a.eval ρ = b.eval ρ := by
  induction c with
  | hyp e => exact h _ _ e
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact l.trans r
  | inject _ ih => exact Nat.succ.inj ih
  | succ _ ih => exact congrArg Nat.succ ih
  | add _ _ l r => simp only [eval, l, r]
  | mul _ _ l r => simp only [eval, l, r]
  | addZero | addSucc | mulZero | mulSucc => rfl

theorem evalNext (t : Num) (ρ : List Nat) (x : Nat) :
    (subTerm nextVar t).eval (x :: ρ) = t.eval ρ := by
  induction t with
  | var => rfl
  | zero => rfl
  | succ | add | mul => simp_all only [subTerm, eval]

theorem gapWitness (a b : Num) (ρ : List Nat) :
    a.eval ρ < b.eval ρ ↔ ∃ z : Nat,
      (subTerm nextVar a).eval (z :: ρ) + (z+1) = (subTerm nextVar b).eval (z :: ρ) := by
  simp only [evalNext]
  constructor
  · intro h
    exact ⟨b.eval ρ - a.eval ρ - 1, by omega⟩
  · rintro ⟨z,h⟩
    omega

end TimeTravelZF.Aux
