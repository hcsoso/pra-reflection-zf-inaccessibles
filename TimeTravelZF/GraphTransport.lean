import TimeTravelZF.AuxTransport

/-! Transport for graph formulas. Each argument position has a separate
slot, including when two arguments happen to be the same object. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F ZF ZF.Bisimulation

inductive Relation where
  | pair
  | ordered
  | entry
  | add
  | mul

namespace Relation

def source : Relation → Nat → Nat → Nat → Formula
  | pair => Omega.pair
  | ordered => Omega.ordered
  | entry => Omega.entry
  | add => Omega.add
  | mul => Omega.mul

def test (R : Relation) (a b c : Nat) :=
  embed (templates.translate (R.source a b c))

variable {n m a b c d e f i j : Nat} {Γ : Ctx}

theorem scope (R : Relation) (ha : a < n) (hb : b < n) (hc : c < n) :
    (R.source a b c).Scoped n := by
  cases R with
  | add => exact Omega.scoped_add ha hb hc
  | mul => exact Omega.scoped_mul ha hb hc
  | _ => simp [source, Omega.entry, Omega.ordered, Omega.pair, ha, hb, hc] <;> omega

theorem fits (R : Relation) (ha : a < n) (hb : b < n) (hc : c < n) :
    (R.test a b c).Fits n m :=
  embed_fits (templates.preservesScope (R.scope ha hb hc)) m

theorem renamed (R : Relation) (σ : Nat → Nat) (a b c : Nat) :
    (R.source a b c).rename σ = R.source (σ a) (σ b) (σ c) := by
  cases R <;> rfl

theorem renameTest (R : Relation) (σ : Nat → Nat) (a b c : Nat) :
    (R.test a b c).rename σ = R.test (σ a) (σ b) (σ c) := by
  unfold test
  rw [embed_rename, ← templates.rename, renamed]

theorem liftTest (R : Relation) (a b c : Nat) :
    (R.test a b c).lift = R.test (a+1) (b+1) (c+1) := R.renameTest _ _ _ _

private def slots (a b c : Nat) := push a (push b (fun _ => c))

private theorem bounded (ha : a < n) (hb : b < n) (hc : c < n) :
    ∀ r, r < 3 → slots a b c r < n := by
  intro r hr
  rcases r with _ | ⟨_ | r⟩
  · exact ha
  · exact hb
  · exact hc

private theorem present (R : Relation) (a b c : Nat) :
    embed ((templates.translate (R.source 0 1 2)).rename (slots a b c)) = R.test a b c := by
  rw [← templates.rename, renamed]
  rfl

def aligned (i j a d : Nat) := a = d ∨ (a = i ∧ d = j) ∨ (a = j ∧ d = i)

def move (R : Relation) (ha : a < n) (hb : b < n) (hc : c < n)
    (hd : d < n) (he : e < n) (hf : f < n) (eq : sameAt i j ∈ Γ)
    (l : aligned i j a d) (mid : aligned i j b e) (r : aligned i j c f)
    (yes : R.test a b c ∈ Γ) (no : (R.test d e f).neg ∈ Γ) : Der n m Γ := by
  rw [← present] at yes no
  refine transportMatrix (R.scope (by decide) (by decide) (by decide))
    (bounded ha hb hc) (bounded hd he hf) ?_ eq yes no
  intro k hk
  rcases k with _ | ⟨_ | k⟩
  · exact l
  · exact mid
  · exact r

def moveMiddle (R : Relation) (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n)
    (eq : sameAt b e ∈ Γ) (yes : R.test a b c ∈ Γ) (no : (R.test a e c).neg ∈ Γ) :
    Der n m Γ :=
  R.move ha hb hc ha he hc eq (Or.inl rfl) (Or.inr (Or.inl ⟨rfl,rfl⟩)) (Or.inl rfl) yes no

end Relation
end TimeTravelZF.Aux.Trace
