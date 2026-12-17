import TimeTravelZF.SpecializeSyntax
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.PRA.Specialize
open PRLogic
variable {m n k : Nat} {Δ : List (Formula m)} {A : Formula m}

theorem casesSub (σ : Fin m → Term n) (t : Term m) (xs : Fin k → Term m) :
    (fun i => (Fin.cases t xs i : Term m).subst σ) =
      (Fin.cases (t.subst σ) (fun i => (xs i).subst σ) : Fin (k+1) → Term n) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem argsSub {l : Nat} (σ : Fin m → Term n) (xs : Fin k → Term m) (gs : Arguments k l) :
    (fun i => (argumentTerms xs gs i).subst σ) =
      argumentTerms (fun i => (xs i).subst σ) gs := by
  match gs with
  | .nil => funext i; exact Fin.elim0 i
  | .cons f gs =>
    have ih := argsSub σ xs gs
    rw [argumentTerms,argumentTerms,casesSub,ih]
    rfl

def equation (σ : Fin m → Term n) (e : Equation A) : Equation (A.subst σ) := by
  cases e with
  | zero xs =>
    rw [Formula.subst,Term.subst_zero]
    exact .zero (fun i => (xs i).subst σ)
  | proj j xs => exact .proj j (fun i => (xs i).subst σ)
  | comp f gs xs =>
    simp only [Formula.subst,Term.subst,argsSub]
    exact .comp f gs (fun i => (xs i).subst σ)
  | recZero b s xs =>
    rw [Formula.subst,Term.subst,casesSub,Term.subst_zero]
    exact .recZero b s (fun i => (xs i).subst σ)
  | recSucc b s xs t =>
    rw [Formula.subst,Term.subst,casesSub,Term.subst_unary,Term.subst,casesSub,casesSub,
      Term.subst,casesSub]
    exact .recSucc b s (fun i => (xs i).subst σ) (t.subst σ)

def position {Δ : List (Formula m)} (σ : Fin m → Term n) (e : Position Δ A) :
    Position (ctx σ Δ) (A.subst σ) :=
  match e with
  | .zero => .zero
  | .succ j => .succ (position σ j)

end TimeTravelZF.Arithmetic.PRA.Specialize
