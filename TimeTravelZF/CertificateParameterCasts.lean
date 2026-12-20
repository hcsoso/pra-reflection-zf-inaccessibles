import TimeTravelZF.CertificateParameterIteration

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m d : Nat} {Δ Γ : List (Formula n)} {A B : Formula n} {x y z : Term n}

/-- A change of formula index does not add a defining equation. -/
theorem safeRec {α : Sort _} {u v : α} (f : α → Formula n) (e : u = v)
    (p : Proof Δ (f u)) :
    safe d (Eq.rec (motive := fun t _ => Proof Δ (f t)) p e) ↔ safe d p := by
  cases e
  rfl

theorem safeND {α : Sort _} {u v : α} (f : α → Formula n) (e : u = v)
    (p : Proof Δ (f u)) :
    safe d (Eq.ndrec (motive := fun t => Proof Δ (f t)) p e) ↔ safe d p := by
  cases e
  rfl

theorem safeCast (e : A = B) (p : Proof Δ A) :
    safe d (Eq.mp (congrArg (Proof Δ) e) p) ↔ safe d p := by
  cases e
  rfl

theorem safeMpr (e : A = B) (p : Proof Δ B) :
    safe d (Eq.mpr (congrArg (Proof Δ) e) p) ↔ safe d p := by
  cases e
  rfl

theorem safeEmbed (d : Nat) (p : Proof Δ A) (e : Embedding Δ Γ) :
    safe d (PRA.embed p e) ↔ safe d p := by
  induction p <;> simp only [PRA.embed, safe, *]

theorem safeUnder (d : Nat) (B : Formula n) (p : Proof Δ A) :
    safe d (PRA.under B p) ↔ safe d p :=
  safeEmbed d p _

theorem safeMprOf (h : Proof Δ A = Proof Δ B) (p : Proof Δ B) (e : A = B) :
    safe d (Eq.mpr h p) ↔ safe d p := by
  cases e
  rfl

theorem safeSymm (d : Nat) (p : Proof Δ (.eq x y)) :
    safe d p.symmEq ↔ safe d p := by
  have inst (t : Term n) :
      (Formula.eq (.var 0) (rise x)).instantiate t = Formula.eq t x := by
    simp only [Formula.instantiate,Formula.subst,Term.subst,Fin.cases_zero,dropRise]
  unfold Proof.symmEq
  erw [safeMprOf _ _ (inst y).symm,safe,safeMprOf _ _ (inst x),safe,and_true]

theorem safeTrans (d : Nat) (p : Proof Δ (.eq x y)) (q : Proof Δ (.eq y z)) :
    safe d (p.eqTrans q) ↔ safe d q ∧ safe d p := by
  have inst (t : Term n) :
      (Formula.eq (rise x) (.var 0)).instantiate t = Formula.eq x t := by
    simp only [Formula.instantiate,Formula.subst,Term.subst,Fin.cases_zero,dropRise]
  unfold Proof.eqTrans
  erw [safeMprOf _ _ (inst z).symm,safe,safeMprOf _ _ (inst y)]

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
