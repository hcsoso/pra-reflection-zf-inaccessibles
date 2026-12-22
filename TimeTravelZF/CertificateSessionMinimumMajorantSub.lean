import TimeTravelZF.CertificateSessionMinimumMajorantFields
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

private theorem substCover {b r : Nat} (P : Formula k) (σ : Fin k → Term m)
    (hs : ∀ i, term (σ i) ≤ b) (hm : m+r ≤ b) (hr : formula P ≤ r) :
    Covers (tree.iter r b) (formula P) (formula (P.subst σ)) := by
  have e (i j : Nat) : tree.iter i (tree.run j) = tree.iter (i+1) j := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg tree.run ih
  induction P generalizing m b r with
  | falsum => exact .fixed _
  | eq x y =>
    exact .join (.fixed _) (.join (Raw.subst x (fun i => Nat.le_trans (hs i) (tree.iterGrow ..)))
      (Raw.subst y (fun i => Nat.le_trans (hs i) (tree.iterGrow ..))))
  | imp _ _ l j | conj _ _ l j =>
    rw [formula] at hr
    exact .join (.fixed _) (.join
      (l _ hs hm (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans left right)) hr))
      (j _ hs hm (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans right right)) hr)))
  | all X ih | ex X ih =>
    rw [formula] at hr
    have h : formula X < r := Nat.lt_of_lt_of_le right hr
    cases r with
    | zero => omega
    | succ r =>
      have t : ∀ i, term (Specialize.lift σ i) ≤ tree.run b := by
        refine Fin.cases ?_ (fun i => ?_)
        · exact Nat.le_trans (show term (Term.var (n := m+1) 0) ≤ b by
            change 1 ≤ b; omega) (tree.grow _)
        · exact (Raw.rename (σ i) Fin.succ (show m+1 ≤ b by omega)).le (hs i)
      have q := ih _ t (Nat.le_trans (show m+1+r ≤ b by omega) (tree.grow _)) (Nat.le_of_lt_succ h)
      rw [e] at q
      exact .join (.fixed _) q

theorem substSize {Z : Aux.F → Formula k} (ts : Aux.F → Fin k → Term m)
    (hz : Below (fun A => formula (Z A))) (ht : ∀ i, Small (fun A => ts A i)) :
    Below (fun A => formula ((Z A).subst (ts A))) := by
  have hx := Below.finite (u := fun A i => term (ts A i)) ht
  apply (((hz.envelope hx).envelope (.constant m)).apply
    (tree.after (tree.repeatAt square .same))).congr
  intro A
  let b := max (max (formula (Z A)) (Slot.maximum (fun i => term (ts A i)))) m
  have t : m + formula (Z A) ≤ square.run b := by
    have a : m ≤ b := Nat.le_max_right ..
    have z : formula (Z A) ≤ b := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
    change _ ≤ node b b
    simp only [node,pair,Nat.lt_irrefl,ite_false]
    omega
  have h := substCover (Z A) (ts A) (b := square.run b) (fun i =>
    Nat.le_trans (Slot.below (fun i => term (ts A i)) i)
      (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_left ..) (square.grow b)))) t (Nat.le_refl _)
  exact (h.weaken (tree.iterLe (show formula (Z A) ≤ b from
    Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)) _)).le
    (Nat.le_trans (Nat.le_trans (Nat.le_add_left ..) t) (tree.iterGrow ..))

theorem fixed {Z : Aux.F → Formula k} (ts : Aux.F → Fin k → Term m)
    (p : ∀ A, Proof [] (Z A)) (lt : ∀ A, Slot.formulaPeak (Z A) < d)
    (hc : Below (fun A => context (Γ A))) (hp : Below (fun A => arithmetic (p A)))
    (ht : ∀ i, Small (fun A => ts A i)) :
    Paid (d := d) (Γ := Γ) (X := fun A => (Z A).subst (ts A))
      (fun A => .fixed (ts A) (p A) (lt A)) :=
  fixedGeneral ts p lt hc hp ht (substSize ts (Below.rawHead (p := p) hp).second ht)

end Paid
end TimeTravelZF.Arithmetic.Certificate.Majorant
