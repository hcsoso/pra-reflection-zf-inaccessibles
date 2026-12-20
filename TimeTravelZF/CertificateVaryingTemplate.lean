import TimeTravelZF.CertificateVaryingTemplateAtomic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Varying
open Aux ZF ZF.ObjectTranslation ZF.Bisimulation
open F
variable {I : Type} {w : Nat} {n m : Nat} {Γ : ZF.Context} {D A : ZF.Formula}
variable {i j k l u : Nat}

namespace Template

theorem recursive (env : I → Fin w → Nat) (a b : I → Nat) {σ τ : Nat → Nat}
    (sc : A.Scoped u) (hs : ∀ z i, i < u → σ i < a z) (ht : ∀ z i, i < u → τ i < a z)
    (eq : ∀ i, i < u → templates.Related Γ (σ i) (τ i))
    (pos : (templates.translate A).rename σ ∈ Γ)
    (neg : ((templates.translate A).rename τ).neg ∈ Γ) :
    UniformTree env (fun z =>
      Der.erase (congruence (transportAt (b z)) A sc (hs z) (ht z) eq pos neg)) := by
  induction A generalizing a u Γ σ τ with
  | eq i j | mem i j =>
    conv => arg 2; ext z; rw [congruence.eq_1]
    apply atomic
  | neg a ih =>
    conv => arg 2; ext z; rw [congruence.eq_1]
    simp only [transportAt,Der.erase]
    apply UniformTree.doubleNeg
    apply ih
  | conj a b ha hb =>
    conv => arg 2; ext z; rw [congruence.eq_1]
    simp only [transportAt,Der.erase]
    apply UniformTree.unpack
    apply UniformTree.split
    · apply ha
    · apply hb
  | ex a ih =>
    conv => arg 2; ext z; rw [congruence.eq_1]
    simp only [transportAt,Der.erase]
    apply UniformTree.witness
    simp (disch := simp only [List.map_cons,RawCode.reassociate,F.inst,embed_rename,
      ZF.Formula.instantiate,embed,RawCode.reopen]) only [RawCode.eraseMp,BinderCode.eraseMpr,Der.erase]
    apply UniformTree.instanceAt
    apply transport
    · intro z; simp only [List.map_cons,RawCode.reassociate,embed_rename,RawCode.dropRename]
    apply transport
    · intro z; simp only [List.map_cons,RawCode.reassociate,embed,RawCode.reopen]
    apply ih

end Template

theorem TraceRules.transportMatrix (env : I → Fin w → Nat)
    (n m : I → Nat) (k i j : Nat) (A : ZF.Formula)
    {G : I → Ctx} (_g : Context env G) (σ τ : Nat → Nat)
    (sc : ∀ _ : I, A.Scoped k) (hs : ∀ z r, r < k → σ r < n z)
    (ht : ∀ z r, r < k → τ r < n z)
    (slots : ∀ _ : I, ∀ r, r < k → σ r = τ r ∨ (σ r = i ∧ τ r = j) ∨ (σ r = j ∧ τ r = i))
    (e : ∀ z, sameAt i j ∈ G z) (yes : ∀ z, F.embed ((templates.translate A).rename σ) ∈ G z)
    (no : ∀ z, (F.embed ((templates.translate A).rename τ)).neg ∈ G z) :
    UniformTree env (fun z =>
      (transportMatrix (m := m z) (sc z) (hs z) (ht z) (slots z) (e z) (yes z) (no z)).erase) := by
  by_cases nonempty : Nonempty I
  · obtain ⟨z⟩ := nonempty
    let Γ := [atom same i j, (templates.translate A).rename σ, ((templates.translate A).rename τ).neg]
    have rel : ∀ r, r < k → templates.Related Γ (σ r) (τ r) := by
      intro r hr
      rcases slots z r hr with h | ⟨a,b⟩ | ⟨a,b⟩
      · exact Or.inl h
      · rw [a,b]; exact Or.inr (Or.inl (List.mem_cons_self ..))
      · rw [a,b]; exact Or.inr (Or.inr (List.mem_cons_self ..))
    exact UniformTree.keep (Context.const env (Γ.map embed)) (Template.recursive env n m
      (sc z) hs ht rel (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  · intro H _
    exact ⟨.zero,fun z => (nonempty ⟨z⟩).elim⟩

end TimeTravelZF.Arithmetic.Certificate.Varying