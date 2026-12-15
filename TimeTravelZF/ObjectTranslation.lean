import TimeTravelZF.SetAxioms

/-! The object part of the interpretation has two binary templates.
Their internal variables are bound. Simultaneous substitution is needed
even for equality, since the two arguments can name the same slot. -/
set_option autoImplicit false

namespace TimeTravelZF.ZF

theorem Formula.rename_agree {n : Nat} {A : Formula} {σ τ : Nat → Nat}
    (h : A.Scoped n) (e : ∀ i, i < n → σ i = τ i) : A.rename σ = A.rename τ := by
  induction A generalizing n σ τ with
  | eq i j | mem i j =>
    simp only [Formula.scoped_eq, Formula.scoped_mem] at h
    simp only [Formula.rename, e i h.1, e j h.2]
  | neg a ih => exact congrArg Formula.neg (ih h e)
  | conj a b ha hb =>
    rw [Formula.scoped_conj] at h
    simp only [Formula.rename, ha h.1 e, hb h.2 e]
  | ex a ih =>
    rw [Formula.scoped_ex] at h
    apply congrArg Formula.ex
    apply ih h
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (e i (Nat.lt_of_succ_lt_succ hi))

structure ObjectTranslation where
  equality : Formula
  membership : Formula
  eqScope : equality.Scoped 2
  memScope : membership.Scoped 2

namespace ObjectTranslation

def atom (D : Formula) (i j : Nat) := D.rename (push i (push j id))

theorem rename_atom {D : Formula} (h : D.Scoped 2) (σ : Nat → Nat) (i j : Nat) :
    (atom D i j).rename σ = atom D (σ i) (σ j) := by
  rw [atom, Formula.rename_comp, atom]
  apply Formula.rename_agree h
  intro k hk
  match k with
  | 0 | 1 => rfl
  | _ + 2 => omega

theorem scoped_atom {D : Formula} {i j n : Nat} (h : D.Scoped 2)
    (hi : i < n) (hj : j < n) : (atom D i j).Scoped n := by
  apply Formula.scoped_rename h
  intro k hk
  match k with
  | 0 => exact hi
  | 1 => exact hj
  | _ + 2 => omega

variable (T : ObjectTranslation)

/-- Expand only the source atoms. The templates use raw object membership. -/
def translate : Formula → Formula
  | .eq i j => atom T.equality i j
  | .mem i j => atom T.membership i j
  | .neg a => (translate a).neg
  | .conj a b => (translate a).conj (translate b)
  | .ex a => (translate a).ex

theorem preservesScope {n : Nat} {A : Formula} (h : A.Scoped n) : (T.translate A).Scoped n := by
  induction A generalizing n with
  | eq i j =>
    rw [Formula.scoped_eq] at h
    exact scoped_atom T.eqScope h.1 h.2
  | mem i j =>
    rw [Formula.scoped_mem] at h
    exact scoped_atom T.memScope h.1 h.2
  | neg a ih => exact ih h
  | conj a b ha hb =>
    rw [Formula.scoped_conj] at h
    exact (Formula.scoped_conj _ _ _).mpr ⟨ha h.1, hb h.2⟩
  | ex a ih =>
    rw [Formula.scoped_ex] at h
    exact (Formula.scoped_ex _ _).mpr (ih h)

theorem rename (A : Formula) (σ : Nat → Nat) :
    T.translate (A.rename σ) = (T.translate A).rename σ := by
  induction A generalizing σ with
  | eq i j => exact (rename_atom T.eqScope σ i j).symm
  | mem i j => exact (rename_atom T.memScope σ i j).symm
  | neg a ih => simp only [translate, Formula.rename, ih]
  | conj a b ha hb => simp only [translate, Formula.rename, ha, hb]
  | ex a ih => simp only [translate, Formula.rename, ih]

theorem lift (A : Formula) : T.translate A.lift = (T.translate A).lift :=
  T.rename A Nat.succ

theorem instantiate (A : Formula) (j : Nat) :
    T.translate (A.instantiate j) = (T.translate A).instantiate j :=
  T.rename A (push j id)

theorem close (A : Formula) (n : Nat) :
    T.translate (A.close n) = (T.translate A).close n := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => rw [Formula.close, Formula.close, ih]; rfl

end ObjectTranslation
end TimeTravelZF.ZF
