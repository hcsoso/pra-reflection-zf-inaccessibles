import TimeTravelZF.CertificateSessionMinimumMajorantReads

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m k : Nat}
set_option maxHeartbeats 4000000
set_option pp.maxSteps 260

namespace Der
open PRA.Specialize

theorem termSub (t : Term m) {σ : Aux.F → Fin m → Term n}
    (h : ∀ i, Small (fun A => σ A i)) : Small (fun A => t.subst (σ A)) := by
  induction t with
  | var i => exact h i
  | app f xs ih =>
    exact Below.app (xs := fun A i => (xs i).subst (σ A))
      (f := fun _ => f) (.constant _) ih

theorem formSub (X : Formula m) {σ : Aux.F → Fin m → Term n}
    (h : ∀ i, Small (fun A => σ A i)) : Below (fun A => formula (X.subst (σ A))) := by
  have lifted {r s : Nat} {τ : Aux.F → Fin r → Term s}
      (u : ∀ i, Small (fun A => τ A i)) : ∀ i, Small (fun A => lift (τ A) i) :=
    Fin.cases (.constant _) (fun i => (u i).liftTerm)
  induction X generalizing n with
  | falsum => exact .constant _
  | eq x y => exact (termSub x h).pair (termSub y h)
  | conj _ _ l r => exact (Below.constant 2).join ((l h).join (r h))
  | imp _ _ l r => exact (Below.constant 3).join ((l h).join (r h))
  | all _ ih => exact (Below.constant 4).join (ih (σ := fun A => lift (σ A)) (lifted h))
  | ex _ ih => exact (Below.constant 5).join (ih (σ := fun A => lift (σ A)) (lifted h))

theorem fixed {X : Formula m} (p : Proof [] X) {σ : Aux.F → Fin m → Term n}
    (h : ∀ i, Small (fun A => σ A i)) : Der (fun A => X.subst (σ A)) := by
  induction m with
  | zero =>
    have e : σ = fun _ => Fin.elim0 := by funext A i; exact Fin.elim0 i
    rw [e]
    exact ⟨fun _ => Specialize.proof Fin.elim0 p,.constant _⟩
  | succ m ih =>
    let τ := fun A i => σ A (Fin.succ i)
    obtain ⟨q,hq⟩ := ih (X := .all X) (.allIntro p) (σ := τ) (fun i => h i.succ)
    have e (A : Aux.F) : X.subst (σ A) = (X.subst (lift (τ A))).instantiate (σ A 0) := by
      unfold Formula.instantiate
      rw [formulaComp]
      congr 1
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change σ A i.succ = ((σ A i.succ).rename Fin.succ).subst (Fin.cases (σ A 0) Term.var)
        rw [Term.subst_rename]
        exact (Term.subst_var _).symm
    refine ⟨fun A => (congrArg (Proof []) (e A)).mpr (.allElim (σ A 0) (q A)),?_⟩
    apply (Below.annotate (Γ := fun _ => []) (.constant _) (formSub X h) 6
      ((h 0).join hq)).congr
    intro A
    apply Nat.le_of_eq
    erw [Raw.mpr (e A),arithmetic,e]
    rfl

theorem exchange {x y : Aux.F → Term n} {X : Aux.F → Formula n}
    (h : Equal x y) (p : Der (fun A => .imp (.eq (x A) .one) (X A)))
    (i : Below (fun A => formula (X A))) (j : Below (fun A => formula (X A).weaken)) :
    Der (fun A => .imp (.eq (y A) .one) (X A)) := by
  let B (A : Aux.F) := Formula.imp (.eq (.var 0) .one) (X A).weaken
  have inst (A : Aux.F) (t : Term n) :
      (B A).instantiate t = Formula.imp (.eq t .one) (X A) := by
    simp only [B, Formula.instantiate,Formula.subst,Term.subst_one,Term.subst,
      Fin.cases_zero,Formula.weaken,Formula.subst_rename]
    rw [show (Fin.cases t Term.var : Fin (n+1) → Term n) ∘ Fin.succ = Term.var by rfl,
      Formula.subst_var]
  obtain ⟨u,hu⟩ := h.cert
  obtain ⟨q,hq⟩ := p
  let r (A : Aux.F) := Proof.replace (B A) (u A)
    ((congrArg (Proof []) (inst A (x A))).mpr (q A))
  refine ⟨fun A => (congrArg (Proof []) (inst A (y A))).mp (r A),?_⟩
  have hb : Below (fun A => formula (B A)) :=
    (Below.constant 3).join ((Below.constant _).join j)
  have hx : Below (fun A => formula (.imp (.eq (y A) .one) (X A))) :=
    (Below.constant 3).join ((h.dst.pair (b := fun _ => .one) (.constant _)).join i)
  apply (Below.annotate (Γ := fun _ => []) (.constant _) hx 14
    (hb.join (hu.join hq))).congr
  intro A
  apply Nat.le_of_eq
  unfold r
  erw [Raw.cast (inst A (y A)).symm _ (congrArg (Proof []) (inst A (y A))).symm,arithmetic,
    Raw.mpr (inst A (x A)),inst]

end Der
end TimeTravelZF.Arithmetic.Certificate.Majorant
