import TimeTravelZF.SetAxioms

/-!
# Explicit ZF proof scripts

The checker reads the rules of §4 downwards. Its context is the list of statements
to be refuted. It keeps old assertions on all branches. Choosing a fresh individual
shifts every old variable, including those of the principal formula. All schema
instances in a script carry their actual matrices.
-/

set_option autoImplicit false

namespace TimeTravelZF.ZF

abbrev Context := List Formula

/-- Each constructor names its principal formula or supplies an explicit cut or axiom. -/
inductive Script where
  | clash (A : Formula)
  | refl (i : Nat)
  | replace (i j : Nat) (B : Formula)
  | ax (I : AxiomInstance)
  | arbitrary (d : Script)
  | unpack (A B : Formula) (d : Script)
  | split (A B : Formula) (l r : Script)
  | witness (A : Formula) (d : Script)
  | instanceAt (A : Formula) (i : Nat) (d : Script)
  | doubleNeg (A : Formula) (d : Script)
  | cut (A : Formula) (l r : Script)
  deriving Repr

namespace Script

/-- The arguments are the number of available variables and the current assertions.
An arbitrary variable makes sense because the domain of first-order ZF is nonempty. -/
def check (n : Nat) (Γ : Context) : Script → Bool
  | .clash A => decide (A ∈ Γ ∧ A.neg ∈ Γ)
  | .refl i => decide (Formula.neg (.eq i i) ∈ Γ)
  | .replace i j B =>
    decide (B.Scoped (n + 1) ∧ Formula.eq i j ∈ Γ ∧
      B.instantiate i ∈ Γ ∧ (B.instantiate j).neg ∈ Γ)
  | .ax I => decide (I.WellScoped ∧ I.formula.neg ∈ Γ)
  | .arbitrary d => d.check (n + 1) (Γ.map Formula.lift)
  | .unpack A B d => decide (A.conj B ∈ Γ) && d.check n (A :: B :: Γ)
  | .split A B l r => decide ((A.conj B).neg ∈ Γ) &&
    l.check n (A.neg :: Γ) && r.check n (B.neg :: Γ)
  | .witness A d => decide (A.ex ∈ Γ) && d.check (n + 1) (A :: Γ.map Formula.lift)
  | .instanceAt A i d => decide (i < n ∧ A.ex.neg ∈ Γ) &&
    d.check n ((A.instantiate i).neg :: Γ)
  | .doubleNeg A d => decide (A.neg.neg ∈ Γ) && d.check n (A :: Γ)
  | .cut A l r => decide (A.Scoped n) && l.check n (A :: Γ) && r.check n (A.neg :: Γ)

/-- Check a closed conclusion or a refutation of the empty list. -/
def proves (d : Script) (A : Formula) : Bool :=
  decide (A.Scoped 0) && d.check 0 [A.neg]

def contradiction (d : Script) : Bool := d.check 0 []

universe u

variable {α : Type u}

/-- A test of the binding and logical rules, relative to an arbitrary interpretation. -/
def Models (R : α → α → Prop) : Prop :=
  ∀ (I : AxiomInstance), I.WellScoped → ∀ ρ, I.formula.Holds R ρ

def Satisfied (R : α → α → Prop) (ρ : Nat → α) (Γ : Context) : Prop :=
  ∀ A ∈ Γ, A.Holds R ρ

variable {R : α → α → Prop} {ρ : Nat → α} {Γ : Context} {n : Nat}

theorem Satisfied.cons {A : Formula} (ctx : Satisfied R ρ Γ) (ha : A.Holds R ρ) :
    Satisfied R ρ (A :: Γ) := by
  intro B hb
  rcases List.mem_cons.mp hb with rfl | h
  · exact ha
  · exact ctx B h

theorem Satisfied.lift (ctx : Satisfied R ρ Γ) (x : α) :
    Satisfied R (push x ρ) (Γ.map Formula.lift) := by
  intro B hb
  obtain ⟨A, ha, rfl⟩ := List.mem_map.mp hb
  exact (A.holds_lift R ρ x).mpr (ctx A ha)

/-- In any model of the named axioms an accepted tree refutes its indicated context.
This theorem is a check on the calculus. The reduction never assumes such a model exists. -/
theorem sound (model : Models R) (d : Script) (ok : d.check n Γ = true)
    (ctx : Satisfied R ρ Γ) : False := by
  induction d generalizing n Γ ρ <;> simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  case clash A => exact (ctx A.neg ok.2) (ctx A ok.1)
  case refl i => exact (ctx _ ok) rfl
  case replace i j B =>
    obtain ⟨_, eq, yes, no⟩ := ok
    have same : ρ i = ρ j := ctx _ eq
    have src := (B.holds_instantiate R ρ i).mp (ctx _ yes)
    rw [same] at src
    exact (ctx _ no) ((B.holds_instantiate R ρ j).mpr src)
  case ax I => exact (ctx _ ok.2) (model I ok.1 ρ)
  case arbitrary d ih => exact ih ok (ctx.lift (ρ 0))
  case unpack A B d ih =>
    have both : A.Holds R ρ ∧ B.Holds R ρ := ctx _ ok.1
    exact ih ok.2 ((ctx.cons both.2).cons both.1)
  case split A B l r il ir =>
    have deny : ¬ (A.Holds R ρ ∧ B.Holds R ρ) := ctx _ ok.1.1
    by_cases h : A.Holds R ρ
    · exact ir ok.2 (ctx.cons (fun hb ↦ deny ⟨h, hb⟩))
    · exact il ok.1.2 (ctx.cons h)
  case witness A d ih =>
    have someValue : ∃ x, A.Holds R (push x ρ) := ctx _ ok.1
    obtain ⟨x, hx⟩ := someValue
    exact ih ok.2 ((ctx.lift x).cons hx)
  case instanceAt A i d ih =>
    have no : ¬ ∃ x, A.Holds R (push x ρ) := ctx _ ok.1.2
    apply ih ok.2 (ctx.cons _)
    exact fun h ↦ no ⟨ρ i, (A.holds_instantiate R ρ i).mp h⟩
  case doubleNeg A d ih =>
    have nn : ¬ ¬ A.Holds R ρ := ctx _ ok.1
    exact nn (fun h ↦ ih ok.2 (ctx.cons h))
  case cut A l r il ir =>
    by_cases h : A.Holds R ρ
    · exact il ok.1.2 (ctx.cons h)
    · exact ir ok.2 (ctx.cons h)

theorem proves_sound {A : Formula} (model : Models R) (d : Script)
    (ok : d.proves A = true) (σ : Nat → α) : A.Holds R σ := by
  apply Classical.byContradiction
  intro no
  have empty : Satisfied R σ [] := by simp [Satisfied]
  simp only [proves, Bool.and_eq_true] at ok
  exact sound model d ok.2 (empty.cons (A := A.neg) no)

/-- A new witness is not a denial of its own reflexive equality. -/
example : (witness (.eq 0 0) (.refl 0)).check 0 [.ex (.eq 0 0)] = false := by decide

example : (ax .powerSet).proves powerSet = true := by decide

example : (ax (.separation 0 (.mem 0 1))).proves
    (AxiomInstance.separation 0 (.mem 0 1)).formula = false := by decide

end Script
end TimeTravelZF.ZF
