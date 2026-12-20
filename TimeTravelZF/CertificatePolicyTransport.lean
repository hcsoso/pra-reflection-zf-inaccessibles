import TimeTravelZF.CertificatePolicyControl

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Program PRLogic PRA Scan Assembly Template
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template.Standard (Admissible Populated)
variable {n m j : Nat} {Γ : List (Formula m)} {A B : Formula m}
variable {slot : Slot 2} {Δ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m}


namespace Procedure


open TreeScan.Travel
variable {x y z : Term m}

def changeAt (gt : 3 < slot.arity) (D : Formula (m+1)) (p : Procedure slot Γ (.eq x y))
    (q : Procedure slot Γ (D.instantiate x)) : Procedure slot Γ (D.instantiate y) := by
  have r : ArithmeticRow Γ (.imp (.eq x y) (.imp (D.instantiate x) (D.instantiate y))) :=
    ⟨.impIntro (.impIntro (.replace D (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero)))), fun _ _ => ⟨trivial,trivial⟩⟩
  exact .impElim (.impElim (.small gt r) p) q

def symm (gt : 3 < slot.arity) (p : Procedure slot Γ (.eq x y)) :
    Procedure slot Γ (.eq y x) :=
  .impElim (.small gt (.impIntro (ArithmeticRow.symmEq (.logical (.premise .zero))))) p

def consEq {f g : Fin j → Term m} (p : Procedure slot Γ (.eq x y))
    (q : ∀ i, Procedure slot Γ (.eq (f i) (g i))) (i : Fin (j+1)) :
    Procedure slot Γ (.eq (Fin.cases x f i) (Fin.cases y g i)) :=
  Fin.cases p q i

open Slot.Replacement (prefixArgs)
variable (D : Formula j) (f g : Fin j → Term m)

def hole (k : Fin j) : Formula (m+1) :=
  D.subst (fun i => if i = k then .var 0 else rise (prefixArgs f g k.val i))

theorem fill (k : Fin j) (t : Term m) :
    (hole D f g k).instantiate t =
      D.subst (fun i => if i = k then t else prefixArgs f g k.val i) := by
  rw [hole,Formula.instantiate,Specialize.formulaComp]
  congr 1
  funext i
  by_cases h : i = k <;> simp only [h,ite_true,ite_false,Term.subst,Fin.cases_zero,dropRise]

theorem pre (k : Fin j) :
    (hole D f g k).instantiate (f k) = D.subst (prefixArgs f g k.val) := by
  rw [fill]
  congr 1
  funext i
  by_cases h : i = k <;> simp [h,prefixArgs]

theorem post (k : Fin j) :
    (hole D f g k).instantiate (g k) = D.subst (prefixArgs f g (k.val + 1)) := by
  rw [fill]
  congr 1
  funext i
  by_cases h : i = k
  · simp [h,prefixArgs]
  · have ne : i.val ≠ k.val := fun e => h (Fin.ext e)
    have same : i.val < k.val+1 ↔ i.val < k.val := by omega
    simp [h,prefixArgs,same]

variable {f g}
def transport (gt : 3 < slot.arity) (eq : ∀ i, Procedure slot Γ (.eq (f i) (g i)))
    (p : Procedure slot Γ (D.subst f)) : Procedure slot Γ (D.subst g) := by
  have stage (k : Nat) (hk : k ≤ j) : Procedure slot Γ (D.subst (prefixArgs f g k)) := by
    induction k with
    | zero =>
      rw [show prefixArgs f g 0 = f by funext i; simp [prefixArgs]]
      exact p
    | succ k ih =>
      let i : Fin j := ⟨k,hk⟩
      have a : Procedure slot Γ ((hole D f g i).instantiate (f i)) := by
        rw [pre]
        exact ih (Nat.le_of_succ_le hk)
      have b := changeAt gt (hole D f g i) (eq i) a
      rw [post] at b
      exact b
  have h := stage j (Nat.le_refl _)
  rw [show prefixArgs f g j = g by funext i; simp [prefixArgs,i.isLt]] at h
  exact h

end Procedure
end TimeTravelZF.Arithmetic.Certificate.Parameter
