import TimeTravelZF.CertificateSessionMinimumMajorantCover
import TimeTravelZF.CertificateWalkSlots

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Scan Assembly Template Parameter
open Pattern (eval consEval numeralEval Slots)
variable {n m b r s : Nat} {ρ : Fin n → Nat} {C : Encoding n}
variable {e : C.E m} {σ : Slots n m} {Δ : List (Formula n)} {w : Term n} {G : Ambient Δ w}

def Expressions (ρ : Fin n → Nat) (C : Encoding n) (b : Nat) (e : C.E m) :=
  ∀ t : Term m, Covers b (term t) (eval ρ (C.expr e t))

def ScopeAt (ρ : Fin n → Nat) (C : Encoding n) (b : Nat) :
    {m : Nat} → C.E m → Nat → Prop
  | _, e, 0 => Expressions ρ C b e
  | _, e, r+1 => Expressions ρ C b e ∧ ScopeAt ρ C b (C.push e) r

namespace ScopeAt
theorem expr (h : ScopeAt ρ C b e r) : Expressions ρ C b e := by
  cases r with
  | zero => exact h
  | succ => exact h.1

theorem narrow (h : ScopeAt ρ C b e r) (le : s ≤ r) : ScopeAt ρ C b e s := by
  induction r generalizing s m with
  | zero =>
    obtain rfl : s = 0 := by omega
    exact h
  | succ r ih =>
    cases s with
    | zero => exact h.1
    | succ s => exact ⟨h.1,ih h.2 (by omega)⟩

theorem push (h : ScopeAt ρ C b e r) (lt : s < r) : ScopeAt ρ C b (C.push e) s :=
  (h.narrow lt).2

theorem form (h : ScopeAt ρ C b e r) (A : Formula m) (le : formula A ≤ r) :
    Covers b (formula A) (eval ρ (C.form e A)) := by
  induction A generalizing r with
  | falsum => exact .consAt (.fixed 0) (.fixed 0)
  | eq x y => exact .consAt (.num 1) (.consAt (h.expr x) (h.expr y))
  | imp A B ih jh =>
    rw [formula] at le
    have l := Nat.le_trans (Nat.le_trans (Nat.le_of_lt left) (Nat.le_of_lt right)) le
    have j := Nat.le_trans (Nat.le_trans (Nat.le_of_lt right) (Nat.le_of_lt right)) le
    exact .consAt (.num 3) (.consAt (ih h l) (jh h j))
  | conj A B ih jh =>
    rw [formula] at le
    have l := Nat.le_trans (Nat.le_trans (Nat.le_of_lt left) (Nat.le_of_lt right)) le
    have j := Nat.le_trans (Nat.le_trans (Nat.le_of_lt right) (Nat.le_of_lt right)) le
    exact .consAt (.num 2) (.consAt (ih h l) (jh h j))
  | all A ih =>
    rw [formula] at le
    exact .consAt (.num 4) (ih (h.push (Nat.lt_of_lt_of_le right le)) (Nat.le_refl _))
  | ex A ih =>
    rw [formula] at le
    exact .consAt (.num 5) (ih (h.push (Nat.lt_of_lt_of_le right le)) (Nat.le_refl _))

theorem stack (h : ScopeAt ρ C b e r) (Γ : List (Formula m))
    (le : context Γ ≤ r) {g : Term n} (base : eval ρ g ≤ b) :
    Covers b (context Γ) (eval ρ (C.stack e g Γ)) := by
  induction Γ with
  | nil => exact .small base
  | cons A Γ ih =>
    rw [context] at le
    exact .consAt (h.form A (Nat.le_trans (Nat.le_of_lt left) le)) (ih (Nat.le_trans (Nat.le_of_lt right) le))

end ScopeAt

structure Cells (ρ : Fin n → Nat) (σ : Slots n m) (b r : Nat) : Prop where
  vars : ∀ d, d ≤ r → ∀ i, eval ρ (σ d i) ≤ b
  localVar : ∀ d, d ≤ r → node 0 d ≤ b

theorem Cells.extend (h : Cells ρ σ b (r+1)) : Cells ρ (Pattern.extend σ) b r where
  vars d hd i := by
    cases i using Fin.cases with
    | zero =>
      change eval ρ (cons .zero (.numeral d)) ≤ b
      rw [consEval,numeralEval]
      exact h.localVar d (by omega)
    | succ j => exact h.vars (d+1) (by omega) j
  localVar d hd := h.localVar d (by omega)

theorem Cells.slot {S : Slot n} (h : Cells ρ σ b r) (ok : Symbols S ρ b) :
    ScopeAt ρ S.language b (m := m) σ r := by
  induction r generalizing m with
  | zero => exact expression ok (h.vars 0 (Nat.le_refl _))
  | succ r ih => exact ⟨expression ok (h.vars 0 (Nat.zero_le _)),ih h.extend⟩

theorem Cells.standard (h : Cells ρ σ b r) :
    ScopeAt ρ (Standard.language n) b (m := m) σ r := by
  have head {m r : Nat} {σ : Slots n m} (u : Cells ρ σ b r) :
      Expressions ρ (Standard.language n) b (m := m) σ := by
    intro t
    induction t with
    | var i => exact .small (u.vars 0 (Nat.zero_le _) i)
    | app f xs ih => exact .consAt (.num 1) (.consAt (.num _) (.consAt (.num _) (tuple ih)))
  induction r generalizing m with
  | zero => exact head h
  | succ r ih => exact ⟨head h,ih h.extend⟩

structure Budget (ρ : Fin n → Nat) (C : Encoding n) (e : C.E m)
    (G : Ambient Δ w) (b r : Nat) : Prop where
  scope : ScopeAt ρ C b e r
  width : eval ρ w + r ≤ b
  tail : ∀ d, d ≤ r → eval ρ (G.tail d) ≤ b

namespace Budget

theorem narrow (h : Budget ρ C e G b r) (le : s ≤ r) : Budget ρ C e G b s where
  scope := h.scope.narrow le
  width := Nat.le_trans (Nat.add_le_add_left le _) h.width
  tail d hd := h.tail d (Nat.le_trans hd le)

theorem push (h : Budget ρ C e G b r) (lt : s < r) : Budget ρ C (C.push e) G.up b s where
  scope := h.scope.push lt
  width := by
    change (eval ρ w).succ + s ≤ b
    have := h.width
    omega
  tail d hd := h.tail (d+1) (by omega)

theorem seq (h : Budget ρ C e G b r) {Γ : List (Formula m)} {A : Formula m}
    (le : sequent Γ A ≤ r) :
    Covers b (sequent Γ A) (eval ρ (Scan.seq w (C.stack e (G.tail 0) Γ) (C.form e A))) := by
  unfold sequent at le
  have l := Nat.le_trans (Nat.le_trans (Nat.le_of_lt left) (Nat.le_of_lt right)) le
  have j := Nat.le_trans (Nat.le_trans (Nat.le_of_lt right) (Nat.le_of_lt right)) le
  exact .consAt (.small (Nat.le_trans (Nat.le_add_right ..) h.width))
    (.consAt (h.scope.stack Γ l (h.tail 0 (Nat.zero_le _))) (h.scope.form A j))

end Budget
end TimeTravelZF.Arithmetic.Certificate.Majorant
