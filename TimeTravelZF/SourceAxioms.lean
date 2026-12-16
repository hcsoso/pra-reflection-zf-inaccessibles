import TimeTravelZF.SchemaStock

/-! Fixed axiom instances need only a weakening at the use site. For
each of the two schemas, pass the entire payload, including the declared
parameter count, to its own proof builder. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation

def dispatch (ps : List (Program 2)) : Program 2 :=
  let frame := pairCode.apply₂ (.proj 0) (pairCode.apply₂ (.zero 2) (.zero 2))
  (which ps).apply₂ frame (.proj 1)

theorem eval_dispatch {ps : List (Program 2)} {k : Nat} {f : Program 2}
    (h : ps[k]? = some f) (p s : Nat) :
    (dispatch ps).eval (two (node k p) s) = f.eval (input k p 0 0 s) := by
  change (which ps).eval (two (pairCode.eval (two (node k p) (pairCode.eval (two 0 0)))) s) = _
  rw [eval_pairCode, eval_pairCode]
  exact eval_which h _ _ _ _

def schema (f : Program 2) := f.apply₂ param stackP

theorem eval_schema (f : Program 2) (k p s : Nat) :
    (schema f).eval (input k p 0 0 s) = f.eval (two p s) := by
  rw [schema, app₂, eval_param]
  rfl

def fixedBranch (I : AxiomInstance) (h : I.WellScoped) := useClosed (axiomLeaf I h)

def axioms (sep rep : Program 2) :=
  [fixedBranch .extensionality trivial, fixedBranch .empty trivial,
    fixedBranch .pairing trivial, fixedBranch .union trivial, fixedBranch .powerSet trivial,
    fixedBranch .infinity trivial, fixedBranch .regularity trivial, schema sep, schema rep]

def axiomsP (sep rep : Program 2) := dispatch (axioms sep rep)

def Realizes (x n : Nat) (Γ : Ctx) : Prop :=
  ∃ t : Tree, t.check n 0 Γ = true ∧ Internal.Stock.SupportedTree t Γ ∧ x = address t Γ

theorem tr_mem {Γ : Context} {A : Formula} (h : A ∈ Γ) :
    tr templates A ∈ target templates Γ :=
  List.mem_map_of_mem (f := F.embed) (List.mem_map_of_mem (f := templates.translate) h)

theorem realizes_refl {n i : Nat} {Γ : Context} (hi : i < n) (h : (Formula.eq i i).neg ∈ Γ) :
    Realizes (reflexivity.eval (two i (contextCode Γ))) n (target templates Γ) :=
  ⟨reflTree i, refl_checked hi (tr_mem h), Internal.Stock.reflSupport _ _, eval_reflexivity i Γ⟩

theorem realizes_fixed (I : AxiomInstance) (sc : I.WellScoped) {n : Nat} {Γ : Context}
    (mem : Internal.Stock.book (axiomLeaf I sc) ∈ Internal.Stock.fixedBooks)
    (h : I.formula.neg ∈ Γ) {ps : List (Program 2)} {k : Nat}
    (code : I.code = node k 0) (pick : ps[k]? = some (fixedBranch I sc)) :
    Realizes ((dispatch ps).eval (two I.code (contextCode Γ))) n (target templates Γ) := by
  rw [code, eval_dispatch pick]
  exact ⟨(axiomLeaf I sc).use, (axiomLeaf I sc).checked (tr_mem h),
    Internal.Stock.fixedUse mem _, eval_useClosed _ (pair (node k 0) (pair 0 0)) Γ⟩

def SchemaOK (kind : Nat → Formula → AxiomInstance) (f : Program 2) : Prop :=
  ∀ {n Γ} k C, (kind k C).WellScoped → (kind k C).formula.neg ∈ Γ →
    Script.ScopedContext n Γ →
    Realizes (f.eval (two (pair k C.code) (contextCode Γ))) n (target templates Γ)

theorem realizes_axioms {sep rep : Program 2} (hs : SchemaOK .separation sep)
    (hr : SchemaOK .replacement rep) (I : AxiomInstance) {n : Nat} {Γ : Context}
    (ok : I.WellScoped) (h : I.formula.neg ∈ Γ) (sc : Script.ScopedContext n Γ) :
    Realizes ((axiomsP sep rep).eval (two I.code (contextCode Γ))) n (target templates Γ) := by
  unfold axiomsP
  cases I with
  | extensionality => exact realizes_fixed _ ok (by
      iterate 1 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..) h (k := 0) rfl rfl
  | empty => exact realizes_fixed _ ok (by
      iterate 2 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..) h (k := 1) rfl rfl
  | pairing => exact realizes_fixed _ ok (by
      iterate 3 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..) h (k := 2) rfl rfl
  | union => exact realizes_fixed _ ok (by
      iterate 4 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..) h (k := 3) rfl rfl
  | powerSet => exact realizes_fixed _ ok (by
      iterate 5 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..) h (k := 4) rfl rfl
  | infinity => exact realizes_fixed _ ok (by
      iterate 6 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..) h (k := 5) rfl rfl
  | regularity => exact realizes_fixed _ ok (by
      iterate 7 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..) h (k := 6) rfl rfl
  | separation k C =>
    rw [AxiomInstance.code, eval_dispatch (k := 7) (f := schema sep) rfl, eval_schema]
    exact hs k C ok h sc
  | replacement k C =>
    rw [AxiomInstance.code, eval_dispatch (k := 8) (f := schema rep) rfl, eval_schema]
    exact hr k C ok h sc

end TimeTravelZF.Aux.Replay.Numeric.Source
