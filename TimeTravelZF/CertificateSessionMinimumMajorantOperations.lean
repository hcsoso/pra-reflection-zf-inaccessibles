import TimeTravelZF.CertificateSessionMinimumMajorantRules

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m k : Nat}
set_option maxHeartbeats 4000000
set_option pp.maxSteps 260

open Pattern (eval)
open MinimumFold
open AmbientData (decoder)
open AmbientData.FramePack (good readSlot)
variable {d : Nat} {Γ : Aux.F → List (Formula m)} {X Y : Aux.F → Formula m}

namespace Paid

variable {x y z a b : Aux.F → Term m}

theorem ends {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (x A) (y A))}
    (h : Paid p) : Small x ∧ Small y := by
  have u : Below (fun A => node 1 (node (term (x A)) (term (y A)))) := h.form
  exact ⟨u.second.first,u.second.second⟩

theorem join (gt : 3 < d)
    {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (X A)}
    {q : ∀ A, Procedure (readSlot m d parameter) (Γ A) (Y A)}
    (h : Paid p) (r : Paid q) :
    Paid (Γ := Γ) (X := fun A => .conj (X A) (Y A))
      (fun A => TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.join gt (p A) (q A)) := by
  have c := h.ctx
  have c1 := h.form.cons c
  have c2 := r.form.cons c1
  have j := h.form.both r.form
  unfold TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.join
  refine impElim (impElim ?_ h) r
  apply small gt
  exact Below.annotate c (h.form.arrow (r.form.arrow j)) 1
    (Below.annotate c1 (r.form.arrow j) 1
      (Below.annotate c2 j 11 ((Below.annotate c2 h.form 0 (.constant 1)).join
        (Below.annotate c2 r.form 0 (.constant 0)))))

theorem chainEq (gt : 3 < d)
    {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (x A) (y A))}
    {q : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (y A) (z A))}
    (h : Paid p) (r : Paid q) :
    Paid (Γ := Γ) (X := fun A => .eq (x A) (z A))
      (fun A => Procedure.chainEq gt (p A) (q A)) := by
  have c := h.ctx
  have c1 := h.form.cons c
  have c2 := r.form.cons c1
  have j := h.ends.1.pair r.ends.2
  unfold Procedure.chainEq
  refine impElim (impElim ?_ h) r
  apply small gt
  change Below (fun A => arithmetic (Proof.impIntro (Proof.impIntro
    (Proof.eqTrans (Δ := Formula.eq (y A) (z A) :: Formula.eq (x A) (y A) :: Γ A)
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))
  simp only [arithmetic,Below.transCode]
  exact Below.annotate c (h.form.arrow (r.form.arrow j)) 1
    (Below.annotate c1 (r.form.arrow j) 1 (Below.annotate c2 j 14
      ((h.ends.1.liftTerm.pair (b := fun _ => .var 0) (.constant _)).join
        ((Below.annotate c2 r.form 0 (.constant 0)).join
          (Below.annotate c2 h.form 0 (.constant 1))))))

theorem replaceRaw {u v : Aux.F → Fin k → Term m} {f : Aux.F → Program k}
    {p : ∀ A, Proof (Γ A) (.eq (x A) (.app (f A) (u A)))}
    {q : ∀ A i, Proof (Γ A) (.eq (u A i) (v A i))}
    (hx : Small x) (hf : Priced f)
    (h₁ : ∀ i, Small (fun A => u A i)) (h₂ : ∀ i, Small (fun A => v A i))
    (hp : Below (fun A => arithmetic (p A)))
    (hq : ∀ i, Below (fun A => arithmetic (q A i))) :
    Below (fun A => arithmetic (Proof.replaceArgs (f := f A) (xs := u A) (ys := v A) (p A) (q A))) := by
  have hctx (A : Aux.F) : context (Γ A) ≤ arithmetic (p A) :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_trans left right)) (Below.sequentAt (p A))
  have hu := Below.finite (u := fun A i => term (u A i)) h₁
  have hv := Below.finite (u := fun A i => term (v A i)) h₂
  have hw := Below.finite (u := fun A i => arithmetic (q A i)) hq
  let c := max 18 (max (m+1) k)
  apply (((Below.constant c).envelope ((hu.envelope hv).envelope
    ((hx.envelope hf).envelope (hp.envelope hw)))).apply Raw.InputsAt.replaceCost).congr
  intro A
  let b := max c (max (max (Slot.maximum (fun i => term (u A i))) (Slot.maximum (fun i => term (v A i))))
    (max (max (term (x A)) (program (f A))) (max (arithmetic (p A))
      (Slot.maximum (fun i => arithmetic (q A i))))))
  have H : b ≤ b := Nat.le_refl _
  obtain ⟨hc,hr⟩ := Nat.max_le.mp H
  obtain ⟨hl,hs⟩ := Nat.max_le.mp hr
  obtain ⟨hu,hv⟩ := Nat.max_le.mp hl
  obtain ⟨hm,hq⟩ := Nat.max_le.mp hs
  obtain ⟨hx,hf⟩ := Nat.max_le.mp hm
  obtain ⟨hp,hw⟩ := Nat.max_le.mp hq
  have j : Raw.InputsAt b (Γ A) (x A) (f A) (u A) (v A) :=
    ⟨(Nat.max_le.mp hc).1,(Nat.max_le.mp (Nat.max_le.mp hc).2).1,
      (Nat.max_le.mp (Nat.max_le.mp hc).2).2,Nat.le_trans (hctx A) hp,hx,hf,
      fun i => Nat.le_trans (Slot.below (fun i => term (u A i)) i) hu,
      fun i => Nat.le_trans (Slot.below (fun i => term (v A i)) i) hv⟩
  exact j.replace (p := p A) (q := fun i => q A i) hp
    (fun i => Nat.le_trans (Slot.below (fun i => arithmetic (q A i)) i) hw)

theorem symmCode {x y : Term m} {Δ : List (Formula m)} (p : Proof Δ (.eq x y)) :
    arithmetic p.symmEq =
    annotated Δ (.eq y x) 14
      (node (formula (.eq (.var 0) (rise x))) (node (arithmetic p) (annotated Δ (.eq x x) 13 0))) := by
  have inst (t : Term m) :
      (Formula.eq (.var 0) (rise x)).instantiate t = Formula.eq t x := by
    simp only [Formula.instantiate,Formula.subst,Term.subst,Fin.cases_zero,dropRise]
  unfold rise at inst ⊢
  unfold Proof.symmEq
  erw [Raw.cast (inst y).symm,arithmetic,Raw.cast (inst x),inst]
  rfl

theorem symm (gt : 3 < d) {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (x A) (y A))}
    (h : Paid p) : Paid (Γ := Γ) (X := fun A => .eq (y A) (x A))
      (fun A => Procedure.symm gt (p A)) := by
  have c := h.form.cons h.ctx
  have j := h.ends.2.pair h.ends.1
  unfold Procedure.symm
  refine impElim ?_ h
  apply small gt
  change Below (fun A => arithmetic (Proof.impIntro
    (Proof.symmEq (Γ := Formula.eq (x A) (y A) :: Γ A) (.logical (.premise .zero)))))
  simp only [arithmetic,symmCode]
  exact Below.annotate h.ctx (h.form.arrow j) 1 (Below.annotate c j 14
    ((Below.pair (a := fun _ => .var 0) (.constant _) h.ends.1.liftTerm).join
      ((Below.annotate c h.form 0 (.constant 0)).join
        (Below.annotate c (h.ends.1.pair h.ends.1) 13 (.constant 0)))))

theorem binary (gt : 3 < d) (f : Program 2)
    {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (x A) (y A))}
    {q : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (a A) (b A))}
    (h : Paid p) (r : Paid q) :
    Paid (Γ := Γ) (X := fun A => .eq (.binary f (x A) (a A)) (.binary f (y A) (b A)))
      (fun A => Procedure.binary gt f (p A) (q A)) := by
  let Δ := fun A => Formula.eq (a A) (b A) :: Formula.eq (x A) (y A) :: Γ A
  let u := fun A => (Fin.cases (x A) (Fin.cases (a A) Fin.elim0) : Fin 2 → Term m)
  let v := fun A => (Fin.cases (y A) (Fin.cases (b A) Fin.elim0) : Fin 2 → Term m)
  let e : ∀ A i, Proof (Δ A) (.eq (u A i) (v A i)) :=
    fun A => Fin.cases (.logical (.premise (.succ .zero)))
      (Fin.cases (.logical (.premise .zero)) (fun i => Fin.elim0 i))
  have hu : ∀ i, Small (fun A => u A i) := Fin.cases h.ends.1 (Fin.cases r.ends.1 (fun i => Fin.elim0 i))
  have hv : ∀ i, Small (fun A => v A i) := Fin.cases h.ends.2 (Fin.cases r.ends.2 (fun i => Fin.elim0 i))
  have l := Below.app (f := fun _ => f) (xs := u) (.constant _) hu
  have j := l.pair (Below.app (f := fun _ => f) (xs := v) (.constant _) hv)
  have c1 := h.form.cons h.ctx
  have c2 := r.form.cons c1
  have z := replaceRaw (Γ := Δ) (u := u) (v := v) (f := fun _ => f)
    (p := fun A => .refl (.app f (u A))) (q := e) l (.constant _) hu hv
    (Below.annotate c2 (l.pair l) 13 (.constant 0))
    (Fin.cases (Below.annotate c2 h.form 0 (.constant 1))
      (Fin.cases (Below.annotate c2 r.form 0 (.constant 0)) (fun i => Fin.elim0 i)))
  unfold Procedure.binary
  refine impElim (impElim ?_ h) r
  apply small gt
  exact Below.annotate h.ctx (h.form.arrow (r.form.arrow j)) 1 (Below.annotate c1 (r.form.arrow j) 1 z)

theorem bound (gt : 3 < d)
    {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (x A) (y A))}
    {q : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (a A) (b A))}
    {u : ∀ A, Procedure (readSlot m d parameter) (Γ A) (Internal.lower (x A) (a A))}
    (h : Paid p) (r : Paid q) (j : Paid u) :
    Paid (Γ := Γ) (X := fun A => Internal.lower (y A) (b A))
      (fun A => Procedure.bound gt (p A) (q A) (u A)) :=
  chainEq gt (symm gt (binary gt .add r (binary gt .sub h r))) (chainEq gt j h)

end Paid
end TimeTravelZF.Arithmetic.Certificate.Majorant
