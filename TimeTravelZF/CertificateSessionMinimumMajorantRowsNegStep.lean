import TimeTravelZF.CertificateSessionMinimumMajorantRowsNegState

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant.NegLift
open Coding Aux.Replay.Numeric PRLogic PRA
variable {V : Type} {n : Nat}

open Data

def target (X : Family V n) (d : Data V) := X d.u d.σ d.v

theorem dataSmall {P : Plan V} {d : Aux.F → Data V} (h : Below (fun A => size P (d A))) :
    Syntax (fun A => (d A).u) ∧ Syntax (fun A => (d A).u.substN (d A).σ) ∧
      Below (fun A => P.cost (d A).v) :=
  ⟨h.congr (fun _ => Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)),
   h.congr (fun _ => Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)),
   h.congr (fun _ => Nat.le_max_right ..)⟩

theorem Rules.atTag {P : Plan V} {X : Family V n} (h : Rules P X) (j : Nat) :
    ∃ f, ∀ i : Data V, tag i.u = j → StepBound (size P) (Child P) (target X) f i := by
  apply stepFamilies (size P) (Child P) (target X) (fun d => tag d.u = j)
  intro d eq cost ih
  let σ A := (d A).σ
  let v A := (d A).v
  obtain ⟨a,b,c⟩ := dataSmall cost
  have kid (e : Aux.F → Data V) (he : ∀ A, Child P (d A) (e A)) :
      Syntax (fun A => (e A).u) ∧ Syntax (fun A => (e A).u.substN (e A).σ) := by
    have m : Below (fun A => mass (e A).u (e A).σ) :=
      cost.congr (fun A => Nat.le_trans (reduced P _ _ (he A)) (Nat.le_max_left ..))
    exact ⟨m.congr (fun _ => Nat.le_max_left ..),m.congr (fun _ => Nat.le_max_right ..)⟩
  by_cases e : j < 8
  · exact h.atom j e (fun A => (d A).u) σ v eq a b c
  have upper : j ≤ 11 := by
    rw [← eq (.roof 0)]
    cases (d (.roof 0)).u <;> simp only [tag] <;> decide
  have cases : j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · have p (A : Aux.F) : ∃ w : Aux.F, (d A).u = .neg w := by
      have t := eq A
      revert t; cases (d A).u <;> intro t <;> simp only [tag] at t <;> first | contradiction | exact ⟨_,rfl⟩
    let l A := Classical.choose (p A)
    have split (A : Aux.F) : d A = ⟨.neg (l A),σ A,v A⟩ := by
      rw [← show (d A).u = .neg (l A) from Classical.choose_spec (p A)]
    have hl (A : Aux.F) : Child P (d A) ⟨l A,σ A,P.neg (v A)⟩ := by
      rw [split A]; exact .neg ..
    have kl := kid (fun A => ⟨l A,σ A,P.neg (v A)⟩) hl
    have out := h.neg l σ v kl.1 kl.2 c (ih (fun A => ⟨l A,σ A,P.neg (v A)⟩) hl)
    rw [funext split]
    exact out
  · have p (A : Aux.F) : ∃ w : Aux.F × Aux.F, (d A).u = .conj w.1 w.2 := by
      have t := eq A
      revert t; cases (d A).u <;> intro t <;> simp only [tag] at t <;> first | contradiction | exact ⟨(_, _),rfl⟩
    let l A := (Classical.choose (p A)).1
    let r A := (Classical.choose (p A)).2
    have split (A : Aux.F) : d A = ⟨.conj (l A) (r A),σ A,v A⟩ := by
      rw [← show (d A).u = .conj (l A) (r A) from Classical.choose_spec (p A)]
    have hl (A : Aux.F) : Child P (d A) ⟨l A,σ A,P.l (v A)⟩ := by
      rw [split A]; exact .l ..
    have hr (A : Aux.F) : Child P (d A) ⟨r A,σ A,P.r (v A)⟩ := by
      rw [split A]; exact .r ..
    have kl := kid (fun A => ⟨l A,σ A,P.l (v A)⟩) hl
    have kr := kid (fun A => ⟨r A,σ A,P.r (v A)⟩) hr
    have out := h.conj l r σ v kl.1 kl.2 kr.1 kr.2 c
      (ih (fun A => ⟨l A,σ A,P.l (v A)⟩) hl) (ih (fun A => ⟨r A,σ A,P.r (v A)⟩) hr)
    rw [funext split]
    exact out
  · have p (A : Aux.F) : ∃ w : Aux.F, (d A).u = .ex w := by
      have t := eq A
      revert t; cases (d A).u <;> intro t <;> simp only [tag] at t <;> first | contradiction | exact ⟨_,rfl⟩
    let l A := Classical.choose (p A)
    have split (A : Aux.F) : d A = ⟨.ex (l A),σ A,v A⟩ := by
      rw [← show (d A).u = .ex (l A) from Classical.choose_spec (p A)]
    have hl (A : Aux.F) : Child P (d A) ⟨l A,σ A,P.obj (v A)⟩ := by
      rw [split A]; exact .obj ..
    have kl := kid (fun A => ⟨l A,σ A,P.obj (v A)⟩) hl
    have out := h.obj l σ v kl.1 kl.2 c (ih (fun A => ⟨l A,σ A,P.obj (v A)⟩) hl)
    rw [funext split]
    exact out
  · have p (A : Aux.F) : ∃ w : Aux.F, (d A).u = .exN w := by
      have t := eq A
      revert t; cases (d A).u <;> intro t <;> simp only [tag] at t <;> first | contradiction | exact ⟨_,rfl⟩
    let l A := Classical.choose (p A)
    have split (A : Aux.F) : d A = ⟨.exN (l A),σ A,v A⟩ := by
      rw [← show (d A).u = .exN (l A) from Classical.choose_spec (p A)]
    have hl (A : Aux.F) : Child P (d A) ⟨l A,Aux.under (σ A),P.num (v A)⟩ := by
      rw [split A]; exact .num ..
    have kl := kid (fun A => ⟨l A,Aux.under (σ A),P.num (v A)⟩) hl
    have out := h.num l σ v kl.1 kl.2 c (ih (fun A => ⟨l A,Aux.under (σ A),P.num (v A)⟩) hl)
    rw [funext split]
    exact out

theorem Rules.derive {P : Plan V} {X : Family V n} (h : Rules P X)
    (u : Aux.F → Aux.F) (σ : Aux.F → Nat → Aux.Num) (v : Aux.F → V)
    (hu : Syntax u) (hs : Syntax (fun A => (u A).substN (σ A)))
    (hv : Below (fun A => P.cost (v A))) : Der (fun A => X (u A) (σ A) (v A)) := by
  have first (m : Nat) : ∃ f, ∀ i : Data V, tag i.u ≤ m → StepBound (size P) (Child P) (target X) f i := by
    induction m with
    | zero =>
      obtain ⟨f,hf⟩ := h.atTag 0
      exact ⟨f,fun i le => hf i (Nat.eq_zero_of_le_zero le)⟩
    | succ m ih =>
      obtain ⟨f,hf⟩ := ih
      obtain ⟨g,hg⟩ := h.atTag (m+1)
      refine ⟨f.sup g,fun i le b hb child => ?_⟩
      rcases Nat.eq_or_lt_of_le le with e | l
      · exact (hg i e b hb child).mono (Nat.le_max_right ..)
      · exact (hf i (Nat.le_of_lt_succ l) b hb child).mono (Nat.le_max_left ..)
  obtain ⟨f,hf⟩ := first 11
  obtain ⟨inc,growth⟩ := Data.growth P
  obtain ⟨b,hb⟩ := inductionBound (size P) rank (Child P) (target X)
    (fun _ => Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))
    (smaller P) inc growth f (fun i => hf i (by cases i.u <;> simp only [tag] <;> decide))
  exact Achieves.family (fun A => hb ⟨u A,σ A,v A⟩) (((hu.envelope hs).envelope hv).apply b)

end TimeTravelZF.Arithmetic.Certificate.Majorant.NegLift
