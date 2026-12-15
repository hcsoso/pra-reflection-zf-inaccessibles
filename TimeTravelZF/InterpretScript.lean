import TimeTravelZF.TemplateCongruence
import TimeTravelZF.ScriptScope

set_option autoImplicit false

namespace TimeTravelZF.ZF.ObjectTranslation

/-- Supply actual target derivations for the nonlogical obligations.
Fresh object introduction is needed even in the empty context. -/
structure Interpretation (T : ObjectTranslation) (R : Nat → Context → Type)
    extends T.Rules R where
  clash : ∀ {n Γ A}, A ∈ Γ → Formula.neg A ∈ Γ → R n Γ
  refl : ∀ {n Γ i}, i < n → (atom T.equality i i).neg ∈ Γ → R n Γ
  axiomCase : ∀ {n Γ} (I : AxiomInstance), I.WellScoped →
    (T.translate I.formula).neg ∈ Γ → R n Γ
  fresh : ∀ {n Γ}, R (n+1) (Γ.map Formula.lift) → R n Γ
  cut : ∀ {n Γ A}, Formula.Scoped n A → R n (A :: Γ) → R n (A.neg :: Γ) → R n Γ

variable {T : ObjectTranslation} {R : Nat → Context → Type}

private theorem shift (T : ObjectTranslation) (Γ : Context) :
    (Γ.map Formula.lift).map T.translate = (Γ.map T.translate).map Formula.lift := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => simp only [List.map_cons, lift, ih]

/-- Structural translation of a checked refutation, with all source
variables and parameters retained in their original order. -/
def interpret (L : Interpretation T R) (d : Script) {n : Nat} {Γ : Context}
    (ok : d.check n Γ = true) (ctx : Script.ScopedContext n Γ) :
    R n (Γ.map T.translate) := by
  cases d <;>
    simp only [Script.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  case clash A =>
    exact L.clash (List.mem_map_of_mem (f := T.translate) ok.1)
      (List.mem_map_of_mem (f := T.translate) ok.2)
  case refl i =>
    have hi := ((Formula.scoped_eq _ _ _).mp (ctx (Formula.eq i i).neg ok)).1
    exact L.refl hi (List.mem_map_of_mem (f := T.translate) ok)
  case replace i j B =>
    obtain ⟨sc, eq, pos, neg⟩ := ok
    obtain ⟨hi, hj⟩ := (Formula.scoped_eq _ _ _).mp (ctx _ eq)
    exact replacement L.toRules B sc hi hj (List.mem_map_of_mem (f := T.translate) eq)
      (List.mem_map_of_mem (f := T.translate) pos) (List.mem_map_of_mem (f := T.translate) neg)
  case ax I => exact L.axiomCase I ok.1 (List.mem_map_of_mem (f := T.translate) ok.2)
  case arbitrary d =>
    apply L.fresh
    rw [← shift]
    exact interpret L d ok ctx.lift
  case unpack A B d =>
    obtain ⟨ha,hb⟩ := (Formula.scoped_conj _ _ _).mp (ctx _ ok.1)
    exact L.unpack (A := T.translate A) (B := T.translate B)
      (List.mem_map_of_mem (f := T.translate) ok.1) (interpret L d ok.2 ((ctx.cons hb).cons ha))
  case split A B d e =>
    obtain ⟨ha,hb⟩ := (Formula.scoped_conj _ _ _).mp (ctx (A.conj B).neg ok.1.1)
    exact L.split (A := T.translate A) (B := T.translate B)
      (List.mem_map_of_mem (f := T.translate) ok.1.1)
      (interpret L d ok.1.2 (ctx.cons ha)) (interpret L e ok.2 (ctx.cons hb))
  case witness A d =>
    have body := (Formula.scoped_ex _ _).mp (ctx _ ok.1)
    apply L.witness (A := T.translate A) (List.mem_map_of_mem (f := T.translate) ok.1)
    rw [← shift]
    exact interpret L d ok.2 (ctx.lift.cons body)
  case instanceAt A i d =>
    have body := (Formula.scoped_ex _ _).mp (ctx A.ex.neg ok.1.2)
    apply L.instanceAt (A := T.translate A) ok.1.1 (List.mem_map_of_mem (f := T.translate) ok.1.2)
    rw [← instantiate]
    exact interpret L d ok.2 (ctx.cons (Formula.scoped_instantiate body ok.1.1))
  case doubleNeg A d =>
    exact L.doubleNeg (A := T.translate A) (List.mem_map_of_mem (f := T.translate) ok.1)
      (interpret L d ok.2 (ctx.cons (ctx A.neg.neg ok.1)))
  case cut A d e =>
    exact L.cut (T.preservesScope ok.1.1) (interpret L d ok.1.2 (ctx.cons ok.1.1)) (interpret L e ok.2 (ctx.cons ok.1.1))

termination_by structural d

end TimeTravelZF.ZF.ObjectTranslation
