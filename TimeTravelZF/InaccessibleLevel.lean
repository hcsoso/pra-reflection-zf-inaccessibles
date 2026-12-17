import TimeTravelZF.InaccessibleDescend
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}

def ltP (x y : Program m) := ifLt x y (constNat m 1) (constNat m 0)
def leP (x y : Program m) := ifLt y x (constNat m 0) (constNat m 1)

theorem ltOK (x y : Program m) (ρ : Fin m → Nat) :
    (ltP x y).eval ρ = 1 ↔ x.eval ρ < y.eval ρ := by
  rw [ltP,eval_ifLt,eval_constNat,eval_constNat]
  split <;> simp_all

theorem leOK (x y : Program m) (ρ : Fin m → Nat) :
    (leP x y).eval ρ = 1 ↔ x.eval ρ ≤ y.eval ρ := by
  rw [leP,eval_ifLt,eval_constNat,eval_constNat]
  split <;> omega

theorem successor (x : Nat) : Program.succ.eval (Fin.cases x Fin.elim0) = x+1 := rfl

def width (n : Nat) : Program 1 :=
  Program.add.apply₂ (constNat 1 n) (Lists.size.apply₁ leftCode)

theorem widthOK (n : Nat) (b : Board) :
    (width n).eval (Fin.cases b.code Fin.elim0) = b.width n := by
  simp only [width,app₂,app₁,eval_constNat,Board.code,eval_leftCode,unpair_pair,Lists.eval_size,
    eval_add,Board.width]

/-- Zero for a missing slot or a permanent roof, one plus the dot code otherwise. -/
def ordinary (n : Nat) : Program 2 :=
  let i : Program 2 := .proj 1
  let N := constNat 2 n
  ifLt i N (constNat 2 0) (Lists.lookup.apply₂ (leftCode.apply₁ (.proj 0)) (sub.apply₂ i N))

theorem ordinaryOK (n : Nat) (b : Board) (i : Nat) :
    (ordinary n).eval (two b.code i) = optionNatCode ((b.ordinary n i).map Dot.code) := by
  simp only [ordinary,eval_ifLt,app₁,app₂,project,first₂,last₂,eval_constNat,eval_sub,
    Board.code,eval_leftCode,unpair_pair,Lists.eval_lookup,Board.ordinary]
  split <;> rfl

def level (n : Nat) : Program 2 :=
  let i : Program 2 := .proj 1
  ifLt i (constNat 2 n) (Program.succ.apply₁ i)
    (leftCode.apply₁ (pred.apply₁ (ordinary n)))

theorem levelOK (n : Nat) (b : Board) (i : Nat) :
    (level n).eval (two b.code i) = b.level n i := by
  simp only [level,eval_ifLt,project,last₂,eval_constNat,app₁,successor,ordinaryOK,eval_pred,
    Board.ordinary,Board.level]
  split
  · rfl
  · cases b.dots[i-n]? with
    | none => rfl
    | some d => simp [optionNatCode,Dot.code,eval_leftCode]

def roof (n : Nat) : Program 2 :=
  let d := pred.apply₁ (ordinary n)
  orP (ltP (.proj 1) (constNat 2 n)) (leftCode.apply₁ (rightCode.apply₁ d))

theorem roofOK (n : Nat) (b : Board) (i : Nat) :
    (roof n).eval (two b.code i) = 1 ↔ b.roof n i = true := by
  simp only [roof,eval_orP,ltOK,project,last₂,eval_constNat,app₁,ordinaryOK,eval_pred,
    Board.roof,Bool.or_eq_true,decide_eq_true_eq]
  cases b.ordinary n i with
  | none =>
    change (i < n ∨ (0 : Nat) = 1) ↔ i < n ∨ false = true
    simp
  | some d =>
    cases hr : d.roof <;> simp [optionNatCode,Dot.code,eval_leftCode,eval_rightCode,hr,boolCode]

end Machine
end TimeTravelZF.Inaccessible
