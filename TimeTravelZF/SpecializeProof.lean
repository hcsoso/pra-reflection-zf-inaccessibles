import TimeTravelZF.SpecializeEquation
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.PRA.Specialize
open PRLogic

def logical {m n : Nat} {Δ : List (Formula m)} {A : Formula m}
    (σ : Fin m → Term n) (h : Derivation Δ A) : Derivation (ctx σ Δ) (A.subst σ) := by
  match h with
  | .premise p => exact .premise (position σ p)
  | .impIntro ih => exact .impIntro (logical σ ih)
  | .impElim f a => exact .impElim (logical σ f) (logical σ a)
  | .conjLeft ih => exact .conjLeft (logical σ ih)
  | .conjRight ih => exact .conjRight (logical σ ih)
  | .allIntro ih =>
    have d := logical (lift σ) ih
    rw [ctxLift] at d
    exact .allIntro d
  | .allElim t ih =>
    rw [instantiate]
    exact .allElim _ (logical σ ih)
  | .exElim ih sub =>
    have d := logical (lift σ) sub
    rw [show ∀ (B : Formula _) (Γ : List (Formula _)), ctx (lift σ) (B :: Γ) =
      B.subst (lift σ) :: ctx (lift σ) Γ from fun _ _ => rfl,ctxLift,shift] at d
    exact .exElim (logical σ ih) d

/-- Simultaneous term substitution, including in deductions with
quantifier-free induction and first-order eigenvariables. -/
def proof {m n : Nat} {Δ : List (Formula m)} {A : Formula m}
    (σ : Fin m → Term n) (h : Proof Δ A) : Proof (ctx σ Δ) (A.subst σ) := by
  match h with
  | .logical d => exact .logical (logical σ d)
  | .equation e => exact .equation (equation σ e)
  | .impIntro ih => exact .impIntro (proof σ ih)
  | .impElim f a => exact .impElim (proof σ f) (proof σ a)
  | .absurd ih => exact .absurd (proof σ ih)
  | .peirce => exact .peirce
  | .conjIntro l r => exact .conjIntro (proof σ l) (proof σ r)
  | .conjLeft ih => exact .conjLeft (proof σ ih)
  | .conjRight ih => exact .conjRight (proof σ ih)
  | .allIntro ih =>
    have d := proof (lift σ) ih
    rw [ctxLift] at d
    exact .allIntro d
  | .allElim t ih =>
    rw [instantiate]
    exact .allElim _ (proof σ ih)
  | .exIntro t ih =>
    have d := proof σ ih
    rw [instantiate] at d
    exact .exIntro _ d
  | .exElim ih sub =>
    have d := proof (lift σ) sub
    rw [show ∀ (B : Formula _) (Γ : List (Formula _)), ctx (lift σ) (B :: Γ) =
      B.subst (lift σ) :: ctx (lift σ) Γ from fun _ _ => rfl,ctxLift,shift] at d
    exact .exElim (proof σ ih) d
  | .refl t => exact .refl _
  | .replace B eq ih =>
    have d := proof σ ih
    rw [instantiate] at d ⊢
    exact .replace _ (proof σ eq) d
  | .succNotZero t =>
    rw [Formula.subst,Formula.subst,Formula.subst,Term.subst_unary,Term.subst_zero]
    exact .succNotZero _
  | .succInj x y =>
    rw [Formula.subst,Formula.subst,Term.subst_unary,Term.subst_unary]
    exact .succInj _ _
  | .induction B q base step =>
    have z := proof σ base
    have s := proof (lift σ) step
    rw [instantiate,Term.subst_zero] at z
    rw [ctxLift,Formula.subst,successor] at s
    exact .induction _ (free _ q) z s

def empty {n : Nat} : (Δ : List (Formula n)) → Embedding [] Δ
  | [] => .empty
  | A :: Δ => .skip A (empty Δ)

def closed {m n : Nat} {Δ : List (Formula n)} {A : Formula m}
    (σ : Fin m → Term n) (h : Proof [] A) : Proof Δ (A.subst σ) :=
  embed (proof σ h) (empty Δ)

end TimeTravelZF.Arithmetic.PRA.Specialize
