import TimeTravelZF.PairRules
import TimeTravelZF.TemplateCongruence

/-! Atomic equality congruence suffices to transport a pure test,
even when the surrounding sequent contains mixed assertions. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Raw
open ZF ObjectTranslation F

def identity : ObjectTranslation := ⟨.eq 0 1, .mem 0 1, by decide, by decide⟩

theorem unchanged (A : Formula) : identity.translate A = A := by
  induction A with
  | eq | mem => rfl
  | neg | conj | ex => simp only [translate, *]

def Target (m n : Nat) (Γ : Context) := Der n m (Γ.map embed)

variable {m n i j k l : Nat} {Γ : Context} {Δ : Ctx}

private theorem mapped {A : Formula} (h : A ∈ Γ) : embed A ∈ Γ.map embed :=
  List.mem_map_of_mem h

private def normalize (hi : i < n) (hj : j < n) (e : identity.Related Γ i j)
    (sub : ∀ A ∈ Γ.map embed, A ∈ Δ) (next : Der n m (eq i j :: Δ)) : Der n m Δ := by
  refine Der.assertEq hi hj ?_ next
  by_cases same : i = j
  · subst j
    exact .refl (List.mem_cons_self ..)
  by_cases forward : Formula.eq i j ∈ Γ
  · exact .clash (A := eq i j) (List.mem_cons_of_mem _ (sub _ (mapped forward)))
      (List.mem_cons_self ..)
  have rev : Formula.eq j i ∈ Γ := (e.resolve_left same).resolve_left forward
  exact Der.symmEq hj (List.mem_cons_of_mem _ (sub _ (mapped rev))) (List.mem_cons_self ..)

private def chain (_hi : i < n) (hj : j < n) (hk : k < n) (_hl : l < n)
    (a : eq i k ∈ Δ) (b : eq j l ∈ Δ) (yes : eq i j ∈ Δ) (no : (eq k l).neg ∈ Δ) :
    Der n m Δ := by
  apply Der.assertEq hj hk (Der.eqCoord (i := i) (j := j) (k := k)
    (by simp [yes]) (by simp [a]) (List.mem_cons_self ..))
  exact Der.eqCoord (i := j) (j := k) (k := l) (List.mem_cons_self ..) (by simp [b])
    (by simp [no])

private def transport (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n)
    (a : eq i k ∈ Δ) (b : eq j l ∈ Δ) (yes : mem i j ∈ Δ) (no : (mem k l).neg ∈ Δ) :
    Der n m Δ := by
  apply Der.assertEq hk hi (Der.symmEq (j := k) hi (by simp [a]) (List.mem_cons_self ..))
  apply Der.assertEq hl hj (Der.symmEq (j := l) hj (by simp [b]) (List.mem_cons_self ..))
  apply Der.assertMem hk hj (Der.eqMember (i := k) (j := i) (b := j) (by simp)
    (by simp [yes]) (List.mem_cons_self ..))
  exact Der.eqContainer (i := l) (j := j) (a := k) (by simp) (List.mem_cons_self ..)
    (by simp [no])

private theorem shift (Γ : Context) :
    (Γ.map Formula.lift).map embed = (Γ.map embed).map F.lift := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => simp only [List.map_cons, Formula.lift, F.lift, embed_rename, ih]

def rules (m : Nat) : identity.Rules (Target m) where
  atomic := by
    intro n Γ D i j k l kind hi hj hk hl e₁ e₂ pos neg
    unfold Target
    apply normalize hi hk e₁ (fun _ h => h)
    apply normalize hj hl e₂ (fun _ h => List.mem_cons_of_mem _ h)
    by_cases h : D = identity.equality
    · subst D
      exact chain hi hj hk hl (by simp) (by simp)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mapped pos)))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mapped neg)))
    · have h' := kind.resolve_left h
      subst D
      exact transport hi hj hk hl (by simp) (by simp)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mapped pos)))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mapped neg)))
  doubleNeg := fun {_ _ A} h d => Der.doubleNeg (A := embed A) (mapped h) d
  unpack := fun {_ _ A B} h d => Der.unpack (A := embed A) (B := embed B) (mapped h) d
  split := fun {_ _ A B} h l r => Der.split (A := embed A) (B := embed B) (mapped h) l r
  witness := by
    intro n Γ A h d
    unfold Target at d
    rw [List.map_cons, shift] at d
    exact Der.witness (A := embed A) (mapped h) d
  instanceAt := by
    intro n Γ A i hi h d
    refine Der.instanceAt (A := embed A) hi (mapped h) ?_
    rw [inst, embed_rename]
    exact d

/-- Both coordinates are substituted at once. The remaining parameters
are shared and may coincide with any of the four coordinates. -/
def transportTest {q : Nat} (A : Formula) (π : Nat → Nat) (sc : A.Scoped (q+2))
    (bound : ∀ r, r < q → π r < n)
    (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n)
    (a : eq i k ∈ Δ) (b : eq j l ∈ Δ)
    (pos : embed (A.rename (push i (push j π))) ∈ Δ)
    (neg : (embed (A.rename (push k (push l π)))).neg ∈ Δ) : Der n m Δ := by
  let σ := push i (push j π)
  let τ := push k (push l π)
  let ctx := [Formula.eq i k, Formula.eq j l, A.rename σ, (A.rename τ).neg]
  have fits (x y : Nat) (hx : x < n) (hy : y < n) :
      ∀ r, r < q+2 → push x (push y π) r < n := by
    intro r hr
    match r with
    | 0 => exact hx
    | 1 => exact hy
    | r+2 => exact bound r (by omega)
  have rel : ∀ r, r < q+2 → identity.Related ctx (σ r) (τ r) := by
    intro r _
    match r with
    | 0 => exact Or.inr (Or.inl (List.mem_cons_self ..))
    | 1 => exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    | _+2 => exact Or.inl rfl
  refine Der.keep (Δ := ctx.map embed) ?_ (congruence (rules m) A sc
    (fits i j hi hj) (fits k l hk hl) rel ?_ ?_)
  · intro X hx
    simp only [ctx, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact a
    · exact b
    · exact pos
    · exact neg
  · rw [unchanged]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · rw [unchanged]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

end TimeTravelZF.Aux.Raw
