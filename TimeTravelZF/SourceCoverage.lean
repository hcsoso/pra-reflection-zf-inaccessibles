import TimeTravelZF.SourceStrategy

/-! A single finite library for the entire source compiler, including
both variable schemas. All statements here refer to numerical evaluation
in Lean. The open PRA interface for lookup is in StockDeductions. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal.Stock
open Arithmetic Arithmetic.Program Arithmetic.Stopping Coding
open Source ZF ZF.Bisimulation

def Available (t : Tree) (g : Ctx) :=
  ∀ e ∈ collect t g, e.valid ∧
    (lookup sourceStock).eval (two (instruction e.tree) (listCode formulaCode e.ctx)) = 1

theorem available {t : Tree} {g : Ctx} (h : SupportedTree t g) : Available t g := by
  intro e he
  exact ⟨sourceValid e (h e he), (lookup_iff _ _ _).mpr ⟨e,h e he,rfl⟩⟩

theorem lowered {t : Tree} {g : Ctx} (h : SupportedTree t g) :
    Available (Replay.lower t g) g :=
  available ((lowerCovered _ _ _).mpr h)

theorem schemaAvailable {kind : Nat → Formula → AxiomInstance} {f : Program 2}
    (valid : SchemaOK kind f) {n : Nat} {Γ : Context} (k : Nat) (A : Formula)
    (sc : (kind k A).WellScoped) (bad : (kind k A).formula.neg ∈ Γ)
    (scope : Script.ScopedContext n Γ) :
    ∃ t : Tree, t.check n 0 (target templates Γ) = true ∧
      f.eval (two (pair k A.code) (contextCode Γ)) = address t (target templates Γ) ∧
      Available (Replay.lower t (target templates Γ)) (target templates Γ) := by
  obtain ⟨t,check,cov,eq⟩ := valid k A sc bad scope
  exact ⟨t,check,eq,lowered cov⟩

theorem separationAvailable {n : Nat} {Γ : Context} (k : Nat) (A : Formula)
    (sc : (AxiomInstance.separation k A).WellScoped)
    (bad : (AxiomInstance.separation k A).formula.neg ∈ Γ)
    (scope : Script.ScopedContext n Γ) :
    ∃ t : Tree, t.check n 0 (target templates Γ) = true ∧
      Family.separationProof.eval (two (pair k A.code) (contextCode Γ)) =
        address t (target templates Γ) ∧
      Available (Replay.lower t (target templates Γ)) (target templates Γ) :=
  schemaAvailable Family.separation_ok k A sc bad scope

theorem replacementAvailable {n : Nat} {Γ : Context} (k : Nat) (A : Formula)
    (sc : (AxiomInstance.replacement k A).WellScoped)
    (bad : (AxiomInstance.replacement k A).formula.neg ∈ Γ)
    (scope : Script.ScopedContext n Γ) :
    ∃ t : Tree, t.check n 0 (target templates Γ) = true ∧
      replacementProof.eval (two (pair k A.code) (contextCode Γ)) =
        address t (target templates Γ) ∧
      Available (Replay.lower t (target templates Γ)) (target templates Γ) :=
  schemaAvailable replacement_ok k A sc bad scope

theorem scriptAvailable (d : Script) {n : Nat} {Γ : Context}
    (ok : d.check n Γ = true) (sc : Script.ScopedContext n Γ) :
    ∃ t : Tree, t.check n 0 (target templates Γ) = true ∧
      ScriptStack.Builds (ScriptStack.action sourceBuilder) [⟨d.code,n,Γ⟩]
        [address t (target templates Γ)] ∧
      Available (Replay.lower t (target templates Γ)) (target templates Γ) := by
  obtain ⟨t,ht,cov,built⟩ := checked_assembly refl_ok replace_ok
    (ax_ok Family.separation_ok replacement_ok) d ok sc
  exact ⟨t,ht,built,lowered cov⟩

theorem sourceAvailable {p : Nat} (ok : refuteZF.eval (Fin.cases p Fin.elim0) = 1) :
    ∃ u : Tree, u.check 0 0 [] = true ∧ Normal u [] ∧
      (compileWith sourceBuilder).eval (Fin.cases p Fin.elim0) = address u [] ∧
      Available u [] := by
  obtain ⟨t,ht,cov,h⟩ := compile_covered replace_ok Family.separation_ok replacement_ok ok
  exact ⟨Replay.lower t [],lower_checked ht (by simp [Scoped]),lower_normal _ _,
    normalize_correct h,lowered cov⟩

end TimeTravelZF.Aux.Replay.Numeric.Internal.Stock
