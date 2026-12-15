import TimeTravelZF.InterpretedPowerSet
import TimeTravelZF.InterpretScript
import TimeTravelZF.Bisimulation

/-! Proof rules for transporting a translated formula. None of the
translated ZF axiom cases is required for this construction. -/

set_option autoImplicit false

namespace TimeTravelZF.Aux
open ZF ZF.Bisimulation ZF.ObjectTranslation

def AtDepth (m n : Nat) (Γ : Context) := Der n m (Γ.map F.embed)

def Target (n : Nat) (Γ : Context) := Der n 0 (Γ.map F.embed)

def AxiomProof (I : AxiomInstance) :=
  ∀ {n : Nat} {Γ : Context}, (templates.translate I.formula).neg ∈ Γ → Target n Γ

theorem shiftContext (Γ : Context) :
    (Γ.map Formula.lift).map F.embed = (Γ.map F.embed).map F.lift := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => simp only [List.map_cons, Formula.lift, F.lift, F.embed_rename, ih]

theorem mapped {A : Formula} {Γ : Context} (h : A ∈ Γ) :
    F.embed A ∈ Γ.map F.embed := List.mem_map_of_mem h

private def normalize {n m i j : Nat} {Γ : Context} {Δ : Ctx}
    (hi : i < n) (hj : j < n) (e : templates.Related Γ i j)
    (sub : ∀ A ∈ Γ.map F.embed, A ∈ Δ)
    (next : Der n m (sameAt i j :: Δ)) : Der n m Δ := by
  refine Der.assertSame hi hj ?_ next
  by_cases ident : i = j
  · subst j
    exact Der.sameRefl hi (List.mem_cons_self ..)
  by_cases forward : atom same i j ∈ Γ
  · exact Der.clash (A := sameAt i j) (List.mem_cons_of_mem _ (sub _ (mapped forward)))
      (List.mem_cons_self ..)
  have rev : atom same j i ∈ Γ := (e.resolve_left ident).resolve_left forward
  exact Der.sameSymm hj hi (List.mem_cons_of_mem _ (sub _ (mapped rev))) (List.mem_cons_self ..)

def transportAt (m : Nat) : templates.Rules (AtDepth m) where
  atomic := by
    intro n Γ D i j k l kind hi hj hk hl e₁ e₂ pos neg
    unfold AtDepth
    apply normalize hk hi e₁.symm (fun _ h => h)
    apply normalize hj hl e₂ (fun _ h => List.mem_cons_of_mem _ h)
    by_cases h : D = same
    · subst D
      exact Der.sameCongr hi hj hk hl
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mapped pos)))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mapped neg)))
    · have hb : D = belongs := kind.resolve_left h
      subst D
      exact Der.belongsCongr hi hj hk hl
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mapped pos)))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mapped neg)))
  doubleNeg := fun {_ _ A} h d => Der.doubleNeg (A := F.embed A) (mapped h) d
  unpack := fun {_ _ A B} h d => Der.unpack (A := F.embed A) (B := F.embed B) (mapped h) d
  split := fun {_ _ A B} h l r => Der.split (A := F.embed A) (B := F.embed B) (mapped h) l r
  witness := by
    intro n Γ A h d
    unfold AtDepth at d
    rw [List.map_cons, shiftContext] at d
    exact Der.witness (A := F.embed A) (mapped h) d
  instanceAt := by
    intro n Γ A i hi h d
    refine Der.instanceAt (A := F.embed A) hi (mapped h) ?_
    rw [F.inst, F.embed_rename]
    exact d

def transportRules : templates.Rules Target := transportAt 0

/-- Change any selected occurrences of a single coordinate. Parameters
outside those occurrences retain exactly the same values. -/
def transportMatrix {n m k i j : Nat} {A : Formula} {Δ : Ctx} {σ τ : Nat → Nat}
    (sc : A.Scoped k) (hs : ∀ r, r < k → σ r < n) (ht : ∀ r, r < k → τ r < n)
    (matchSlots : ∀ r, r < k → σ r = τ r ∨ (σ r = i ∧ τ r = j) ∨ (σ r = j ∧ τ r = i))
    (e : sameAt i j ∈ Δ) (yes : F.embed ((templates.translate A).rename σ) ∈ Δ)
    (no : (F.embed ((templates.translate A).rename τ)).neg ∈ Δ) : Der n m Δ := by
  let Γ := [atom same i j, (templates.translate A).rename σ, ((templates.translate A).rename τ).neg]
  have rel : ∀ r, r < k → templates.Related Γ (σ r) (τ r) := by
    intro r hr
    rcases matchSlots r hr with h | ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inl h
    · rw [a, b]
      exact Or.inr (Or.inl (List.mem_cons_self ..))
    · rw [a, b]
      exact Or.inr (Or.inr (List.mem_cons_self ..))
  refine Der.keep (Δ := Γ.map F.embed) ?_ (congruence (transportAt m) A sc hs ht rel
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  intro X hx
  simp only [Γ, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact e
  · exact yes
  · exact no

/-- Each denied universal closure supplies one fresh parameter. -/
def openSchema {n k : Nat} {A : Formula} {Γ : Ctx}
    (bad : (F.embed (templates.translate (A.close k))).neg ∈ Γ)
    (next : ∀ {Δ : Ctx}, (F.embed (templates.translate A)).neg ∈ Δ → Der (n+k) 0 Δ) :
    Der n 0 Γ := by
  induction k generalizing A with
  | zero => exact next bad
  | succ k ih =>
    refine ih (A := A.all) bad ?_
    intro Δ h
    apply Der.denyAll (A := F.embed (templates.translate A)) h
    exact next (List.mem_cons_self ..)

end TimeTravelZF.Aux
