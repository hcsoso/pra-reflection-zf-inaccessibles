import TimeTravelZF.CertificateSessionMinimumMajorantSpecialize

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


structure Paid (h : ∀ A, Procedure (readSlot m d parameter) (Γ A) (X A)) : Prop where
  ctx : Below (fun A => context (Γ A))
  form : Below (fun A => formula (X A))
  cost : HasBound (d := d) (Γ := Γ) (X := X) h

namespace Below

theorem first {u v : Aux.F → Nat} (h : Below (fun A => node (u A) (v A))) : Below u :=
  h.congr (fun _ => Nat.le_of_lt left)

theorem second {u v : Aux.F → Nat} (h : Below (fun A => node (u A) (v A))) : Below v :=
  h.congr (fun _ => Nat.le_of_lt right)

theorem arrow (h : Below (fun A => formula (X A))) (r : Below (fun A => formula (Y A))) :
    Below (fun A => formula (.imp (X A) (Y A))) := (constant 3).join (h.join r)
theorem both (h : Below (fun A => formula (X A))) (r : Below (fun A => formula (Y A))) :
    Below (fun A => formula (.conj (X A) (Y A))) := (constant 2).join (h.join r)

theorem sequentAt {n : Nat} {Δ : List (Formula n)} {P : Formula n} (p : Proof Δ P) :
    sequent Δ P ≤ arithmetic p := by
  have aux {n : Nat} (Δ : List (Formula n)) (P : Formula n) (i j : Nat) :
      sequent Δ P ≤ annotated Δ P i j := Nat.le_of_lt left
  cases p with
  | logical l => cases l <;> exact aux _ _ _ _
  | _ => exact aux _ _ _ _

theorem rawHead {p : ∀ A, Proof (Γ A) (X A)} (h : Below (fun A => arithmetic (p A))) :
    Below (fun A => node (context (Γ A)) (formula (X A))) :=
  h.congr (fun A => Nat.le_trans (Nat.le_of_lt right) (sequentAt (p A)))

end Below

namespace Paid

theorem small (gt : 3 < d) {p : ∀ A, ArithmeticRow (Γ A) (X A)}
    (hp : Below (fun A => arithmetic (p A).raw)) :
    Paid (d := d) (Γ := Γ) (X := X) (fun A => .small gt (p A)) := by
  have h := Below.rawHead (p := fun A => (p A).raw) hp
  exact ⟨h.first,h.second,smallAt gt p hp⟩

theorem refl (gt : 3 < d) (hc : Below (fun A => context (Γ A))) {x : Aux.F → Term m}
    (hx : Small x) : Paid (d := d) (Γ := Γ) (X := fun A => .eq (x A) (x A))
      (fun A => .small gt (.refl (x A))) :=
  small (p := fun A => .refl (x A)) gt (Below.annotate hc (hx.pair hx) 13 (.constant 0))

theorem givenAt (gt : 3 < d) {u : ∀ A, Position (Γ A) (X A)}
    (hc : Below (fun A => context (Γ A))) (hx : Below (fun A => formula (X A)))
    (hi : Below (fun A => position (u A))) :
    Paid (d := d) (Γ := Γ) (X := X) (fun A => .logical (.premise (u A))) :=
  small (p := fun A => .logical (.premise (u A))) gt (Below.annotate hc hx 0 hi)

theorem fixedGeneral {Z : Aux.F → Formula k} (ts : Aux.F → Fin k → Term m)
    (p : ∀ A, Proof [] (Z A)) (lt : ∀ A, Slot.formulaPeak (Z A) < d)
    (hc : Below (fun A => context (Γ A))) (hp : Below (fun A => arithmetic (p A)))
    (ht : ∀ i, Small (fun A => ts A i))
    (hf : Below (fun A => formula ((Z A).subst (ts A)))) :
    Paid (d := d) (Γ := Γ) (X := fun A => (Z A).subst (ts A))
      (fun A => .fixed (ts A) (p A) (lt A)) := by
  refine ⟨hc,hf,?_⟩
  have hts := Below.finite (u := fun A i => term (ts A i)) ht
  obtain ⟨f,hf⟩ := (hc.envelope hp).envelope hts
  obtain ⟨g,hg⟩ := canonical (Δ := []) m d parameter
  obtain ⟨u,hu⟩ := majorize Shift.form
  refine ⟨(tree.after (Resources.expanded u)).after (g.after f),fun A z => ?_⟩
  let b := max (formulaCode A) z
  have h : ∀ i, two (formulaCode A) z i ≤ f.run b :=
    fun i => Fin.cases (Nat.le_trans (Nat.le_max_left ..) (f.grow _))
      (Fin.cases (Nat.le_trans (Nat.le_max_right ..) (f.grow _)) (fun j => Fin.elim0 j)) i
  have coeff : max (max (context (Γ A)) (arithmetic (p A))) (Slot.maximum (fun i => term (ts A i))) ≤ f.run b :=
    Nat.le_trans (hf A) (f.mono (Nat.le_max_left ..))
  obtain ⟨l,r⟩ := Nat.max_le.mp coeff
  exact (hg _ _ h).fixedBound hu (fun _ t => nomatch t) (good m d parameter)
    ((decoder m).env parameter) (ts A) (p A) (lt A)
    (fun i => Nat.le_trans (Slot.below (fun i => term (ts A i)) i)
      (Nat.le_trans r (g.grow _))) (Nat.max_le.mp l).1 (Nat.max_le.mp l).2

theorem fixedLaw {Z : Formula k} (ts : Aux.F → Fin k → Term m)
    (p : Proof [] Z) (lt : Slot.formulaPeak Z < d)
    (hc : Below (fun A => context (Γ A))) (ht : ∀ i, Small (fun A => ts A i)) :
    Paid (d := d) (Γ := Γ) (X := fun A => Z.subst (ts A))
      (fun A => .fixed (ts A) p lt) :=
  fixedGeneral (Z := fun _ => Z) ts (fun _ => p) (fun _ => lt) hc (.constant _) ht (Der.formSub Z ht)

end Paid
end TimeTravelZF.Arithmetic.Certificate.Majorant
