import TimeTravelZF.CertificateRules

/-! The three remaining numerical specifications concern PRA deductions,
instances of induction on histories, and context lifting. All recursive
inferences are handled by induction on the actual proof code. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Scan.Rules
open PRLogic Program Stopping Coding MP
variable {L : HistoryInduction.Language} {R : Rules}

structure Exact (L : HistoryInduction.Language) (R : Rules) : Prop where
  baseSound : ∀ x, let s := R.base.eval (Fin.cases x Fin.elim0)
    s = 0 ∨ Represents L (node 0 x) s
  baseComplete : ∀ {n : Nat} {Γ : List (Formula n)} {A : Formula n} (h : PRA.Proof Γ A),
    R.base.eval (Fin.cases (node (sequent Γ A) (arithmetic h)) Fin.elim0) = sequent Γ A
  tiSound : ∀ x, let s := R.induction.eval (Fin.cases x Fin.elim0)
    s = 0 ∨ Represents L (node 1 x) s
  tiComplete : ∀ {n : Nat} (Γ : List (Formula n)) (F : HistoryInduction.Family n),
    let s := sequent Γ (HistoryInduction.instanceFor L F)
    R.induction.eval (Fin.cases (node s (node (term F.budgetPred) (formula F.property))) Fin.elim0) = s
  scopeIff : ∀ n g h, R.scope.eval (three n g h) = 1 ↔
    ∃ (A : Formula n) (Γ : List (Formula n)), g = context (A :: Γ) ∧
      h = context ((A :: Γ).map Formula.weaken)

namespace Exact
variable (E : Exact L R)

theorem atGeneral (R : Rules) (x : Nat) :
    value R.scanner (node 5 x) = R.general.eval (two (fstN x) (value R.scanner (sndN x))) := by
  rw [rest _ _ _ (by decide) (by decide) (by decide),generalRead]
  rfl

include E
theorem generalSound (x : Nat) (ih : CorrectAt L R.scanner (sndN x)) :
    CorrectAt L R.scanner (node 5 x) := by
  unfold CorrectAt
  rw [atGeneral]
  rcases ih with fail | ⟨n,Δ,B,d,ed,e⟩
  · exact .inl (by rw [fail,generalZero])
  rw [e]
  have r := R.generalValue n (fstN x) (context Δ) (formula B)
  unfold conclusion at r
  unfold sequent
  rw [r]
  cases n with
  | zero => exact .inl rfl
  | succ n =>
    simp only [Nat.succ_ne_zero,Nat.add_sub_cancel,↓reduceIte]
    split
    next hit =>
      obtain ⟨A,Γ,g,h⟩ := (E.scopeIff _ _ _).mp hit
      have eq := contextUnique _ _ h
      subst Δ
      have nz : x ≠ 0 := by
        intro hx
        rw [hx,fstZero] at g
        exact node_ne_nil _ _ g.symm
      have enc : x = node (context (A :: Γ)) (deduction d) :=
        (fields x nz).trans (by rw [g,ed])
      exact .inr ⟨n,A :: Γ,.all B,.allIntro d,congrArg (node 5) enc,by rw [g]; rfl⟩
    next => exact .inl rfl

theorem sound (p : Nat) : CorrectAt L R.scanner p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases zero : p = 0
    · subst p; exact .inl R.startZero
    obtain ⟨i,x,rfl⟩ : ∃ i x, p = node i x := ⟨_,_,fields p zero⟩
    by_cases h₄ : i = 4
    · subst i; exact binderSound (ih x (right_lt_node _ _))
    by_cases h₂ : i = 2
    · subst i; exact introSound (ih x (right_lt_node _ _))
    by_cases h₃ : i = 3
    · subst i; exact mpSound x (ih _ (bounds x).1) (ih _ (bounds x).2)
    by_cases h₅ : i = 5
    · subst i
      exact E.generalSound x (ih _ (Nat.lt_of_le_of_lt
        (Nat.le_trans (unpair_snd_le _) (Nat.sub_le _ _)) (right_lt_node _ _)))
    unfold CorrectAt
    rw [rest _ _ _ h₄ h₂ h₃]
    by_cases h₀ : i = 0
    · subst i; exact E.baseSound x
    by_cases h₁ : i = 1
    · subst i; exact E.tiSound x
    simp only [h₀,h₁,h₅,↓reduceIte]
    exact .inl trivial

theorem complete {n : Nat} {Γ : List (Formula n)} {B : Formula n}
    (d : HistoryInduction.Proof L Γ B) :
    value R.scanner (deduction d) = sequent Γ B := by
  induction d with
  | arithmetic h =>
    rw [deduction,rest _ _ _ (by decide) (by decide) (by decide)]
    exact E.baseComplete h
  | ti F =>
    rw [deduction,rest _ _ _ (by decide) (by decide) (by decide)]
    exact E.tiComplete _ F
  | @impIntro n Γ A B h ih =>
    rw [deduction,scanner,core,normalForm _ _ _ (by decide)]
    change discharge.eval (Fin.cases (value R.scanner (deduction h)) Fin.elim0) = _
    rw [ih]
    exact dischargeCons _ _ _ _
  | mp f a i j => exact mpComplete i j
  | @allIntro n Γ A h ih =>
    cases Γ with
    | nil =>
      rw [deduction,generalization,branch]
      simp only [↓reduceIte,ih,List.map_nil,sequent,promoteValue,context,formula,
        Nat.succ_ne_zero,Nat.add_sub_cancel]
    | cons B Γ =>
      rw [deduction,generalization,atGeneral,fstNode,sndNode,ih]
      have hit := (E.scopeIff n (context (B :: Γ))
        (context ((B :: Γ).map Formula.weaken))).mpr ⟨B,Γ,rfl,rfl⟩
      exact (R.generalValue _ _ _ _).trans (by
        simp only [Nat.succ_ne_zero,Nat.add_sub_cancel,hit,↓reduceIte]
        rfl)

theorem verifies {n : Nat} (B : Formula n) (p : Nat) :
    R.verify.eval (three n (formula B) p) = 1 ↔
      ∃ d : HistoryInduction.Proof L [] B, p = deduction d := by
  constructor
  · exact acceptedProof (E.sound p)
  · rintro ⟨d,rfl⟩
    exact (checkValue _ _ _ _).mpr (E.complete d)

end Exact
end TimeTravelZF.Arithmetic.Certificate.Scan.Rules