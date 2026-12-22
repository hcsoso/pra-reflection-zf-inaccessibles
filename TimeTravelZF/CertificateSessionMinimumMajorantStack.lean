import TimeTravelZF.CertificateSessionMinimumMajorantFixed
import TimeTravelZF.CertificateTupleDown

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Scan Assembly Template Parameter
open Pattern (eval consEval numeralEval Slots)
open Template.Standard (Admissible)
variable {m k b r : Nat} {ρ : Fin 2 → Nat}
variable {Δ : List (Formula 2)} {w g a u : Term 2} {G : Ambient Δ w}
variable {Γ : List (Formula m)} {A : Formula m} {S : Slot 2} {σ : Slots 2 m}


def tree := square.repeatAt .same .same

theorem Covers.le {x y : Nat} (h : Covers b x y) (le : x ≤ b) : y ≤ tree.run b := by
  have e := h.bound
  rw [Nat.max_eq_right le] at e
  exact Nat.le_trans e (square.iterLe le _)

theorem raised {f : Bound} (hf : controls Shift.form f) {t : Term 2}
    (h : eval ρ t ≤ b) (d : Nat) :
    eval ρ (Nat.repeat raisedGoal d t) ≤ f.iter d b := by
  induction d with
  | zero => exact h
  | succ d ih =>
    change eval ρ (.binary Shift.form (Nat.repeat raisedGoal d t) .zero) ≤ f.run (f.iter d b)
    rw [TupleCode.binaryEval]
    apply hf
    intro i
    exact Fin.cases ih (Fin.cases (Nat.zero_le _) (fun j => Fin.elim0 j)) i

structure Resources (ρ : Fin 2 → Nat) (S : Slot 2) (σ : Slots 2 m)
    (G : Ambient Δ w) (b r : Nat) : Prop where
  symbols : Symbols S ρ b
  cells : Cells ρ σ b r
  width : eval ρ w + r ≤ b
  tail : ∀ d, d ≤ r → eval ρ (G.tail d) ≤ b

namespace Resources

variable {f : Bound}

theorem basic (h : Resources ρ S σ G b r) : Budget ρ S.language (m := m) σ G b r :=
  ⟨h.cells.slot h.symbols,h.width,h.tail⟩

theorem stacked (h : Resources ρ S σ G b r) (hf : controls Shift.form f)
    (ok : S.Good Δ) (v : Admissible Δ σ w) (d : Nat) (hd : d ≤ r) (hr : r ≤ b)
    (hc : context Γ ≤ r) :
    Covers (f.iter b (tree.run b)) (context Γ) (eval ρ ((S.stack ok v G Γ).tail d)) := by
  induction Γ with
  | nil => exact .small (Nat.le_trans (h.tail d hd) (Nat.le_trans (tree.grow b) (f.iterGrow ..)))
  | cons A Γ ih =>
    rw [context] at hc
    have la := Nat.le_trans (Nat.le_of_lt left) hc
    have e : eval ρ (S.form σ A) ≤ tree.run b :=
      (h.basic.scope.form A la).le (Nat.le_trans la hr)
    have q := Nat.le_trans (raised hf e d) (f.iterLe (Nat.le_trans hd hr) _)
    exact Covers.consAt (.small q) (ih (Nat.le_trans (Nat.le_of_lt right) hc))

def expanded (f : Bound) := tree.after (f.repeatAt tree .same)

theorem plug (h : Resources ρ S σ G b r) (hf : controls Shift.form f)
    (ok : S.Good Δ) (v : Admissible Δ σ w) (ts : Fin k → Term m)
    (ht : ∀ i, term (ts i) ≤ b) (hc : context Γ ≤ r) :
    Budget ρ (Standard.language 2) (m := k) (S.plug σ ts) (S.stack ok v G Γ)
      ((expanded f).run b) r := by
  have hr : r ≤ b := Nat.le_trans (Nat.le_add_left ..) h.width
  have le : b ≤ f.iter b (tree.run b) := Nat.le_trans (tree.grow b) (f.iterGrow ..)
  refine ⟨Cells.standard ?_,Nat.le_trans h.width ((expanded f).grow b),?_⟩
  · constructor
    · intro d hd i
      exact Nat.le_trans ((expression h.symbols (h.cells.vars d hd) (ts i)).le (ht i))
        (tree.mono le)
    · intro d hd
      exact Nat.le_trans (h.cells.localVar d hd) ((expanded f).grow b)
  · intro d hd
    exact (h.stacked hf ok v d hd hr hc).le (Nat.le_trans hc (Nat.le_trans hr le))

theorem fixedBound (h : Resources ρ S σ G b r) (hf : controls Shift.form f)
    (sat : Pattern.Standard.sat ρ Δ) (ok : S.Good Δ) (v : Admissible Δ σ w)
    (ts : Fin k → Term m) {D : Formula k} (p : Proof [] D) (lt : Slot.formulaPeak D < S.arity)
    (ht : ∀ i, term (ts i) ≤ b) (hc : context Γ ≤ r) (hp : arithmetic p ≤ r) :
    eval ρ ((Procedure.fixed (slot := S) (Γ := Γ) ts p lt).run ok v G).code ≤
      (tree.after (expanded f)).run b := by
  have hr : r ≤ b := Nat.le_trans (Nat.le_add_left ..) h.width
  exact (procedure sat ok v ts p lt ((h.plug hf ok v ts ht hc).narrow hp)).le
    (Nat.le_trans hp (Nat.le_trans hr ((expanded f).grow b)))

theorem smallBound (h : Resources ρ S σ G b r)
    (sat : Pattern.Standard.sat ρ Δ) (ok : S.Good Δ) (v : Admissible Δ σ w)
    (gt : 3 < S.arity) (p : ArithmeticRow Γ A) (hp : arithmetic p.raw ≤ r) :
    eval ρ ((Procedure.small (slot := S) gt p).run ok v G).code ≤ tree.run b :=
  (small sat ok v gt p (h.basic.narrow hp)).le
    (Nat.le_trans hp (Nat.le_trans (Nat.le_add_left ..) h.width))

end Resources
end TimeTravelZF.Arithmetic.Certificate.Majorant
