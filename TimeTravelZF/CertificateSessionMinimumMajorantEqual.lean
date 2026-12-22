import TimeTravelZF.CertificateSessionMinimumMajorantResume

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m k : Nat}
set_option maxHeartbeats 4000000
set_option pp.maxSteps 260


abbrev Small (x : Aux.F → Term n) := Below (fun A => term (x A))
abbrev Priced (x : Aux.F → Program n) := Below (fun A => program (x A))

def Der (X : Aux.F → Formula n) :=
  ∃ p : ∀ A, Proof [] (X A), Below (fun A => arithmetic (p A))

structure Equal (x y : Aux.F → Term n) : Prop where
  src : Small x
  dst : Small y
  cert : Der (fun A => .eq (x A) (y A))

namespace Equal
variable {x y z : Aux.F → Term n} {f : Aux.F → Program m}
variable {u v : Aux.F → Fin m → Term n}

theorem fixed {a b : Term n} (p : Proof [] (.eq a b)) :
    Equal (fun _ => a) (fun _ => b) :=
  ⟨.constant _,.constant _,fun _ => p,.constant _⟩

theorem refl (hx : Small x) : Equal x x :=
  ⟨hx,hx,fun A => .refl (x A),Below.annotate (Γ := fun _ => []) (.constant _)
    (hx.pair hx) 13 (.constant 0)⟩

theorem trans (h : Equal x y) (q : Equal y z) : Equal x z := by
  obtain ⟨p,hp⟩ := h.cert
  obtain ⟨r,hr⟩ := q.cert
  exact ⟨h.src,q.dst,fun A => (p A).eqTrans (r A),
    Below.trans (Γ := fun _ => []) (.constant _) h.src q.dst hp hr⟩

theorem changeRight (h : Equal x y) (e : ∀ A, y A = z A) : Equal x z := by
  rw [← funext e]; exact h

theorem test (σ : Fin m → Term n) {t : Aux.F → Term m} (ht : Small t) :
    Equal (fun A => .app (Test.term (t A)) σ) (fun A => (t A).subst σ) := by
  refine ⟨Below.app (xs := fun _ => σ) ht.compiled (fun i => .constant _),?_,
    fun A => Test.termEq σ (t A),Below.test (Γ := fun _ => []) σ (.constant _) ht⟩
  let z := Slot.maximum (fun i => term (σ i))
  apply ((ht.envelope (.constant z)).apply tree).congr
  intro A
  exact (Raw.subst (t A) (xs := σ) (fun i =>
    Nat.le_trans (Slot.below (fun i => term (σ i)) i) (Nat.le_max_right ..))).le (Nat.le_max_left ..)

private theorem witnesses {P : Fin m → Type} {Q : ∀ i, P i → Prop}
    (h : ∀ i, ∃ w, Q i w) : ∃ w : ∀ i, P i, ∀ i, Q i (w i) := by
  induction m with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨w,hw⟩ := h 0
    obtain ⟨z,hz⟩ := ih (P := fun i => P i.succ) (Q := fun i => Q i.succ) (fun i => h i.succ)
    exact ⟨Fin.cases w z,Fin.cases hw hz⟩

theorem symm (h : Equal x y) : Equal y x := by
  obtain ⟨p,hp⟩ := h.cert
  obtain ⟨q,hq⟩ := (refl h.src).cert
  let B (A : Aux.F) := Formula.eq (.var 0) (rise (x A))
  have inst (A : Aux.F) (t : Term n) :
      (B A).instantiate t = Formula.eq t (x A) := by
    simp only [B,Formula.instantiate,Formula.subst,Term.subst,Fin.cases_zero,dropRise]
  let r (A : Aux.F) := Proof.replace (B A) (p A)
    ((congrArg (Proof []) (inst A (x A))).mpr (q A))
  refine ⟨h.dst,h.src,fun A => (congrArg (Proof []) (inst A (y A))).mp (r A),?_⟩
  apply (Below.annotate (Γ := fun _ => []) (.constant _) (h.dst.pair h.src) 14
    ((Below.pair (a := fun _ => .var 0) (.constant _) h.src.liftTerm).join (hp.join hq))).congr
  intro A
  apply Nat.le_of_eq
  unfold r
  erw [Raw.cast (inst A (y A)).symm _ (congrArg (Proof []) (inst A (y A))).symm,arithmetic,Raw.mpr (inst A (x A)),inst]

theorem replace (hf : Priced f)
    (h : Equal x (fun A => .app (f A) (u A)))
    (r : ∀ i, Equal (fun A => u A i) (fun A => v A i)) :
    Equal x (fun A => .app (f A) (v A)) := by
  obtain ⟨p,hp⟩ := h.cert
  obtain ⟨q,hq⟩ := witnesses
    (P := fun i => ∀ A, Proof [] (.eq (u A i) (v A i)))
    (Q := fun _ q => Below (fun A => arithmetic (q A))) (fun i => (r i).cert)
  have hu := Below.finite (u := fun A i => term (u A i)) (fun i => (r i).src)
  have hv := Below.finite (u := fun A i => term (v A i)) (fun i => (r i).dst)
  have hw := Below.finite (u := fun A i => arithmetic (q i A)) hq
  refine ⟨h.src,Below.app hf (fun i => (r i).dst),fun A =>
    Proof.replaceArgs (f := f A) (xs := u A) (ys := v A) (p A) (fun i => q i A),?_⟩
  let c := max 18 (max (n+1) m)
  apply (((Below.constant c).envelope ((hu.envelope hv).envelope
    ((h.src.envelope hf).envelope (hp.envelope hw)))).apply Raw.InputsAt.replaceCost).congr
  intro A
  let b := max c (max (max (Slot.maximum (fun i => term (u A i))) (Slot.maximum (fun i => term (v A i))))
    (max (max (term (x A)) (program (f A))) (max (arithmetic (p A))
      (Slot.maximum (fun i => arithmetic (q i A))))))
  have H : b ≤ b := Nat.le_refl _
  obtain ⟨hc,hr⟩ := Nat.max_le.mp H
  obtain ⟨hl,hs⟩ := Nat.max_le.mp hr
  obtain ⟨hu,hv⟩ := Nat.max_le.mp hl
  obtain ⟨hm,hq⟩ := Nat.max_le.mp hs
  obtain ⟨hx,hf⟩ := Nat.max_le.mp hm
  obtain ⟨hp,hw⟩ := Nat.max_le.mp hq
  have j : Raw.InputsAt b [] (x A) (f A) (u A) (v A) :=
    ⟨(Nat.max_le.mp hc).1,(Nat.max_le.mp (Nat.max_le.mp hc).2).1,
      (Nat.max_le.mp (Nat.max_le.mp hc).2).2,Nat.zero_le _,hx,hf,
      fun i => Nat.le_trans (Slot.below (fun i => term (u A i)) i) hu,
      fun i => Nat.le_trans (Slot.below (fun i => term (v A i)) i) hv⟩
  exact j.replace (p := p A) (q := fun i => q i A) hp
    (fun i => Nat.le_trans (Slot.below (fun i => arithmetic (q i A)) i) hw)

end Equal
end TimeTravelZF.Arithmetic.Certificate.Majorant
