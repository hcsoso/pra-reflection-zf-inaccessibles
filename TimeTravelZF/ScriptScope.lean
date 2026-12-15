import TimeTravelZF.SetCodes

/-!
# Scope of accepted ZF scripts

The equality leaves recover their variable bounds from the context. To use this
fact at any depth, the induction checks the exact context passed to each child,
including the shift of all old assertions across an eigenvariable.
-/

set_option autoImplicit false

namespace TimeTravelZF.ZF.Script

/-- All assertions in the current list use the available variables. -/
def ScopedContext (n : Nat) (Γ : Context) : Prop :=
  ∀ A ∈ Γ, A.Scoped n

variable {n : Nat} {Γ : Context} {A : Formula} {d : Script}

theorem ScopedContext.cons (ctx : ScopedContext n Γ) (h : A.Scoped n) :
    ScopedContext n (A :: Γ) := by
  intro B hb
  rcases List.mem_cons.mp hb with rfl | old
  · exact h
  · exact ctx _ old

theorem ScopedContext.lift (ctx : ScopedContext n Γ) :
    ScopedContext (n + 1) (Γ.map Formula.lift) := by
  intro B hb
  obtain ⟨C, hc, rfl⟩ := List.mem_map.mp hb
  exact Formula.scoped_lift (ctx _ hc)

/-- Scope of all data carried by the script, including the matrices before
instantiation. A schema has its own declared parameter count. -/
def indicesInRange (n : Nat) : Script → Prop
  | .clash A => A.Scoped n
  | .refl i => i < n
  | .replace i j B => i < n ∧ j < n ∧ B.Scoped (n + 1) ∧
      (B.instantiate i).Scoped n ∧ (B.instantiate j).Scoped n
  | .ax I => I.WellScoped ∧ I.formula.Scoped 0
  | .arbitrary child => indicesInRange (n + 1) child
  | .unpack A B child => A.Scoped n ∧ B.Scoped n ∧ indicesInRange n child
  | .split A B left right =>
      A.Scoped n ∧ B.Scoped n ∧ indicesInRange n left ∧ indicesInRange n right
  | .witness A child => A.Scoped (n + 1) ∧ indicesInRange (n + 1) child
  | .instanceAt A i child =>
      i < n ∧ A.Scoped (n + 1) ∧ (A.instantiate i).Scoped n ∧ indicesInRange n child
  | .doubleNeg A child => A.Scoped n ∧ indicesInRange n child
  | .cut A left right => A.Scoped n ∧ indicesInRange n left ∧ indicesInRange n right

/-- Even rules without explicit index tests respect scope on every accepted branch. -/
theorem check_indicesInRange (ok : d.check n Γ = true) (ctx : ScopedContext n Γ) :
    d.indicesInRange n := by
  induction d generalizing n Γ <;>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok <;> rw [indicesInRange]
  case clash A => exact ctx A ok.1
  case refl i =>
    have valid := (Formula.scoped_neg _ _).mp (ctx _ ok)
    exact ((Formula.scoped_eq _ _ _).mp valid).1
  case replace i j B =>
    obtain ⟨matrix, eq, _, _⟩ := ok
    obtain ⟨hi, hj⟩ := (Formula.scoped_eq _ _ _).mp (ctx _ eq)
    exact ⟨hi, hj, matrix, Formula.scoped_instantiate matrix hi,
      Formula.scoped_instantiate matrix hj⟩
  case ax I => exact ⟨ok.1, AxiomInstance.scoped_formula ok.1⟩
  case arbitrary child ih => exact ih ok ctx.lift
  case unpack A B child ih =>
    obtain ⟨ha, hb⟩ := (Formula.scoped_conj _ _ _).mp (ctx _ ok.1)
    exact ⟨ha, hb, ih ok.2 ((ctx.cons hb).cons ha)⟩
  case split A B left right il ir =>
    have both := (Formula.scoped_neg _ _).mp (ctx _ ok.1.1)
    obtain ⟨ha, hb⟩ := (Formula.scoped_conj _ _ _).mp both
    exact ⟨ha, hb, il ok.1.2 (ctx.cons ((Formula.scoped_neg _ _).mpr ha)),
      ir ok.2 (ctx.cons ((Formula.scoped_neg _ _).mpr hb))⟩
  case witness A child ih =>
    have body := (Formula.scoped_ex _ _).mp (ctx _ ok.1)
    exact ⟨body, ih ok.2 (ctx.lift.cons body)⟩
  case instanceAt A i child ih =>
    have body := (Formula.scoped_ex _ _).mp ((Formula.scoped_neg _ _).mp (ctx _ ok.1.2))
    have inst := Formula.scoped_instantiate body ok.1.1
    exact ⟨ok.1.1, body, inst, ih ok.2 (ctx.cons ((Formula.scoped_neg _ _).mpr inst))⟩
  case doubleNeg A child ih =>
    have ha : A.Scoped n := ctx A.neg.neg ok.1
    exact ⟨ha, ih ok.2 (ctx.cons ha)⟩
  case cut A left right il ir =>
    exact ⟨ok.1.1, il ok.1.2 (ctx.cons ok.1.1),
      ir ok.2 (ctx.cons ((Formula.scoped_neg _ _).mpr ok.1.1))⟩

theorem proves_indicesInRange (ok : d.proves A = true) : d.indicesInRange 0 := by
  simp only [proves, Bool.and_eq_true, decide_eq_true_eq] at ok
  have empty : ScopedContext 0 [] := by simp [ScopedContext]
  exact check_indicesInRange ok.2 (empty.cons ((Formula.scoped_neg _ _).mpr ok.1))

theorem contradiction_indicesInRange (ok : d.contradiction = true) : d.indicesInRange 0 :=
  check_indicesInRange (n := 0) (Γ := []) ok (by simp [ScopedContext])

end TimeTravelZF.ZF.Script

namespace TimeTravelZF.ZF

/-- Scope follows directly from acceptance of a pair of numerical codes. -/
theorem prfZF_indicesInRange {p a : Nat} (ok : PrfZF p a = true) :
    ∃ (d : Script) (A : Formula), d.code = p ∧ A.code = a ∧ d.proves A = true ∧
      A.Scoped 0 ∧ d.indicesInRange 0 := by
  obtain ⟨d, A, hd, ha, verified⟩ := prfZF_iff.mp ok
  refine ⟨d, A, hd, ha, verified, ?_, Script.proves_indicesInRange verified⟩
  simp only [Script.proves, Bool.and_eq_true, decide_eq_true_eq] at verified
  exact verified.1

theorem contradictionZF_indicesInRange {p : Nat} (ok : ContradictionZF p = true) :
    ∃ d : Script, d.code = p ∧ d.contradiction = true ∧ d.indicesInRange 0 := by
  obtain ⟨d, hd, verified⟩ := contradictionZF_iff.mp ok
  exact ⟨d, hd, verified, Script.contradiction_indicesInRange verified⟩

end TimeTravelZF.ZF
