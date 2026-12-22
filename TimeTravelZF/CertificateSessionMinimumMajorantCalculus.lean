import TimeTravelZF.CertificateSessionMinimumMajorantNext

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs

namespace Below
variable {n m k : Nat} {Δ : List (Formula n)}
variable {x y z : Aux.F → Nat} {a b c : Aux.F → Term n}
variable {f : Aux.F → Program m} {xs : Aux.F → Fin m → Term n}

theorem apply (h : Below x) (p : Bound) : Below (fun A => p.run (x A)) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨p.after f,fun A => p.mono (hf A)⟩

theorem envelope (h : Below x) (j : Below y) : Below (fun A => max (x A) (y A)) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := j
  exact ⟨f.sup g,fun A => Nat.max_le.mpr ⟨Nat.le_trans (hf A) (Nat.le_max_left ..),
    Nat.le_trans (hg A) (Nat.le_max_right ..)⟩⟩

theorem finite {u : Aux.F → Fin m → Nat} (h : ∀ i, Below (fun A => u A i)) :
    Below (fun A => Slot.maximum (u A)) := by
  induction m with
  | zero => exact constant 0
  | succ m ih => exact (h 0).envelope (ih (u := fun A i => u A i.succ) (fun i => h i.succ))

theorem vectorOf {u : Aux.F → Fin m → Nat} (h : ∀ i, Below (fun A => u A i)) :
    Below (fun A => vector (u A)) := by
  induction m with
  | zero => exact constant 0
  | succ m ih => exact (h 0).join (ih (u := fun A i => u A i.succ) (fun i => h i.succ))

theorem app (hf : Below (fun A => program (f A))) (hx : ∀ i, Below (fun A => term (xs A i))) :
    Below (fun A => term (.app (f A) (xs A))) :=
  (constant 1).join ((constant m).join (hf.join (vectorOf (u := fun A i => term (xs A i)) hx)))

theorem pair (ha : Below (fun A => term (a A))) (hb : Below (fun A => term (b A))) :
    Below (fun A => formula (.eq (a A) (b A))) := (constant 1).join (ha.join hb)

theorem annotate {Γ : Aux.F → List (Formula n)} {B : Aux.F → Formula n}
    (hc : Below (fun A => context (Γ A))) (hb : Below (fun A => formula (B A)))
    (j : Nat) (h : Below x) : Below (fun A => annotated (Γ A) (B A) j (x A)) :=
  ((constant n).join (hc.join hb)).join ((constant j).join h)

theorem liftTerm (ha : Below (fun A => term (a A))) :
    Below (fun A => term (rise (a A))) := by
  apply ((ha.envelope (constant (n+1))).apply tree).congr
  intro A
  exact (Raw.rename (a A) Fin.succ (Nat.le_max_right ..)).le (Nat.le_max_left ..)

theorem compiled (ha : Below (fun A => term (a A))) :
    Below (fun A => program (Test.term (a A))) := by
  obtain ⟨f,hf⟩ := majorize CompileTerm.compiler
  apply (ha.apply f).congr
  intro A
  rw [← CompileTerm.exactCode]
  exact hf _ _ (fun i => Fin.cases (Nat.le_refl _) (fun j => Fin.elim0 j) i)

theorem transCode {x y z : Term n} (p : Proof Δ (.eq x y)) (q : Proof Δ (.eq y z)) :
    arithmetic (p.eqTrans q) =
    annotated Δ (.eq x z) 14
      (node (formula (.eq (rise x) (.var 0))) (node (arithmetic q) (arithmetic p))) := by
  have inst (t : Term n) :
      (Formula.eq (rise x) (.var 0)).instantiate t = Formula.eq x t := by
    simp only [Formula.instantiate,Formula.subst,Term.subst,Fin.cases_zero,dropRise]
  unfold Proof.eqTrans
  erw [Raw.cast (inst z).symm,arithmetic,Raw.cast (inst y),inst]
  rfl

theorem trans {Γ : Aux.F → List (Formula n)}
    {p : ∀ A, Proof (Γ A) (.eq (a A) (b A))} {q : ∀ A, Proof (Γ A) (.eq (b A) (c A))}
    (hc : Below (fun A => context (Γ A))) (ha : Below (fun A => term (a A)))
    (hz : Below (fun A => term (c A))) (hp : Below (fun A => arithmetic (p A)))
    (hq : Below (fun A => arithmetic (q A))) :
    Below (fun A => arithmetic ((p A).eqTrans (q A))) := by
  simp only [transCode]
  exact annotate hc (ha.pair hz) 14
    ((ha.liftTerm.pair (b := fun _ => .var 0) (constant _)).join (hq.join hp))


theorem fixedCall (σ : Fin m → Term n) (fs : Arguments m k)
    (τ : Fin k → Term n) (q : ∀ i, Proof Δ (.eq (argumentTerms σ fs i) (τ i)))
    {v : Aux.F → Program k} (hv : Below (fun A => program (v A))) :
    Below (fun A => arithmetic (Proof.replaceArgs (f := v A) (xs := argumentTerms σ fs)
      (ys := τ) (.equation (.comp _ fs σ)) q)) := by
  let x := argumentTerms σ fs
  let src (A : Aux.F) := Term.app (.comp (v A) fs) σ
  have u : Below (fun A => program (.comp (v A) fs)) :=
    (constant 3).join ((constant k).join (hv.join (constant (args fs))))
  have s : Below (fun A => term (src A)) :=
    app (xs := fun _ => σ) u (fun _ => constant _)
  have t : Below (fun A => term (.app (v A) x)) :=
    app (xs := fun _ => x) hv (fun _ => constant _)
  have w : Below (fun A => arithmetic (Proof.equation (Δ := Δ) (.comp (v A) fs σ))) :=
    annotate (Γ := fun _ => Δ) (constant _) (s.pair t) 8 (constant 2)
  let c := max 18 (max (n+1) (max k (max (context Δ)
    (max (Slot.maximum (fun i => term (x i))) (max (Slot.maximum (fun i => term (τ i)))
      (Slot.maximum (fun i => arithmetic (q i))))))))
  refine (((constant c).envelope (s.envelope (hv.envelope w))).apply Raw.InputsAt.replaceCost).congr ?_
  intro A
  let p := Proof.equation (Δ := Δ) (.comp (v A) fs σ)
  let b := max c (max (term (src A)) (max (program (v A)) (arithmetic p)))
  have h : 18 ≤ b ∧ n+1 ≤ b ∧ k ≤ b ∧ context Δ ≤ b ∧
      Slot.maximum (fun i => term (x i)) ≤ b ∧ Slot.maximum (fun i => term (τ i)) ≤ b ∧
      Slot.maximum (fun i => arithmetic (q i)) ≤ b ∧ term (src A) ≤ b ∧
      program (v A) ≤ b ∧ arithmetic p ≤ b := by unfold b c; omega
  obtain ⟨j,l,r,g,hx,hy,hq,hs,hv,hp⟩ := h
  have data : Raw.InputsAt b Δ (src A) (v A) x τ :=
    ⟨j,l,r,g,hs,hv,fun i => Nat.le_trans (Slot.below (fun i => term (x i)) i) hx,
      fun i => Nat.le_trans (Slot.below (fun i => term (τ i)) i) hy⟩
  exact data.replace (p := p) (q := q) hp
    (fun i => Nat.le_trans (Slot.below (fun i => arithmetic (q i)) i) hq)


theorem readTerm (σ : Fin m → Term n) (fs : Arguments m k)
    (τ : Fin k → Term n) (q : ∀ i, Proof Δ (.eq (argumentTerms σ fs i) (τ i)))
    (v : Aux.F → Term k) (w : Aux.F → Term n)
    (e : ∀ A, (v A).subst τ = w A)
    (hv : Below (fun A => term (v A))) (hw : Below (fun A => term (w A))) :
    Below (fun A =>
      let eq := congrArg (fun y => Formula.eq (.app (Test.term (v A)) τ) y) (e A)
      let r := (congrArg (Proof Δ) eq).mp (Test.termEq τ (v A))
      arithmetic ((Proof.replaceArgs (f := Test.term (v A)) (xs := argumentTerms σ fs)
        (ys := τ) (.equation (.comp _ fs σ)) q).eqTrans r)) := by
  have h := hv.compiled
  have u : Below (fun A => program (.comp (Test.term (v A)) fs)) :=
    (constant 3).join ((constant k).join (h.join (constant (args fs))))
  have start := app (xs := fun _ => σ) u (fun _ => constant _)
  have hc : Below (fun _ : Aux.F => context Δ) := constant _
  have read := test (Γ := fun _ => Δ) τ hc hv
  refine trans (Γ := fun _ => Δ) hc start hw (fixedCall σ fs τ q h) ?_
  apply read.congr
  intro A
  have castEq {X Y : Formula n} (i : X = Y) (p : Proof Δ X) (e : Proof Δ X = Proof Δ Y) :
      arithmetic (e.mp p) = arithmetic p := by cases i; rfl
  exact Nat.le_of_eq (castEq (congrArg (fun y => Formula.eq (.app (Test.term (v A)) τ) y) (e A)) _ _)

end Below
end TimeTravelZF.Arithmetic.Certificate.Majorant
