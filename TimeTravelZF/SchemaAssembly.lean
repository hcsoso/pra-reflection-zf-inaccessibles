import TimeTravelZF.SchemaClosure

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Schema
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation Clause Matrix

/-- The inner proof depends on the matrix and parameter count alone. -/
def BodyOK (arity : Nat) (template : Formula → Formula) (f : Program 2) : Prop :=
  ∀ {k : Nat} {A : Formula}, A.Scoped (k+arity) →
    Realizes (f.eval (two A.code k)) k [(image (template A)).neg]

def TemplateOK (template : Formula → Formula) (p : Program 2) : Prop :=
  ∀ A : Formula, ∀ k, p.eval (two A.code k) = (template A).code

def finishWith (loop template proof : Program 2) : Program 2 :=
  let arg : Program 2 := .proj 0
  let k := leftCode.apply₁ arg
  let a := rightCode.apply₁ arg
  let start := pairCode.apply₂ (template.apply₂ a k) (proof.apply₂ a k)
  rightCode.apply₁ (loop.apply₂ k start)

theorem finish_eq (loop template proof : Program 2) (a k g : Nat) :
    (finishWith loop template proof).eval (two (pair k a) g) =
    (unpair (loop.eval (two k (pair (template.eval (two a k)) (proof.eval (two a k)))))).2 := by
  simp only [finishWith, app₁, app₂, project, first₂, eval_leftCode, eval_rightCode,
    unpair_pair, eval_pairCode]

def assemble (template proof : Program 2) :=
  weakenP (finishWith (repeatP advance) template proof) (global templates)

theorem assemble_ok {arity : Nat} {T : Formula → Formula} {p f : Program 2}
    (ht : TemplateOK T p) (hf : BodyOK arity T f) {k n : Nat} {A : Formula} {Γ : Context}
    (sc : A.Scoped (k+arity)) (bad : ((T A).close k).neg ∈ Γ) :
    Realizes ((assemble p f).eval (two (pair k A.code) (contextCode Γ))) n (target templates Γ) := by
  have start : Valid (0+k) (T A) (pair (T A).code (f.eval (two A.code k))) := by
    rw [Nat.zero_add]
    exact ⟨_,rfl,hf sc⟩
  obtain ⟨v,eq,t,checked,cov,addr⟩ := close_ok start
  unfold assemble
  refine import_ok (Δ := [(image ((T A).close k)).neg]) (eval_global _ _ _) ?_ ?_
  · rw [finish_eq, ht A k, eq, unpair_pair]
    exact ⟨t,Tree.moreDepth checked (Nat.zero_le _) (Nat.le_refl _),cov,addr⟩
  · intro X h
    cases List.mem_singleton.mp h
    exact tr_mem bad

theorem separation_ok {p f : Program 2} (ht : TemplateOK separationTemplate p)
    (hf : BodyOK 1 separationTemplate f) : SchemaOK .separation (assemble p f) := by
  intro n Γ k A sc bad _
  exact assemble_ok ht hf (A := A) (k := k) sc bad

theorem replacement_ok {p f : Program 2} (ht : TemplateOK replacementTemplate p)
    (hf : BodyOK 2 replacementTemplate f) : SchemaOK .replacement (assemble p f) := by
  intro n Γ k A sc bad _
  exact assemble_ok ht hf (A := A) (k := k) sc bad

end TimeTravelZF.Aux.Replay.Numeric.Source.Schema
