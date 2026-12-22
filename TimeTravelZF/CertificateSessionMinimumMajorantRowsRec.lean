import TimeTravelZF.CertificateSessionMinimumMajorantRowsUniform

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Aux.Replay.Numeric PRLogic PRA
variable {I : Type} {n : Nat}

def Achieves (X : Formula n) (b : Nat) := ∃ p : Proof [] X, arithmetic p ≤ b

theorem Achieves.mono {X : Formula n} {b c : Nat} (h : Achieves X b) (le : b ≤ c) :
    Achieves X c :=
  let ⟨p,hp⟩ := h
  ⟨p,Nat.le_trans hp le⟩

theorem Achieves.family {X : Aux.F → Formula n} {b : Aux.F → Nat}
    (h : ∀ A, Achieves (X A) (b A)) (l : Below b) : Der X := by
  let p A := Classical.choose (h A)
  exact ⟨p,l.congr (fun A => Classical.choose_spec (h A))⟩

def StepBound (cost : I → Nat) (child : I → I → Prop) (X : I → Formula n) (f : Bound) (i : I) :=
  ∀ b, cost i ≤ b → (∀ j, child i j → Achieves (X j) b) → Achieves (X i) (f.run b)

theorem inductionBound (cost rank : I → Nat) (child : I → I → Prop) (X : I → Formula n)
    (r : ∀ i, rank i ≤ cost i) (smaller : ∀ i j, child i j → rank j < rank i)
    (inc : Bound) (growth : ∀ i j, child i j → cost j ≤ inc.run (cost i))
    (step : Bound) (rule : ∀ i, StepBound cost child X step i) :
    ∃ b : Bound, ∀ i, Achieves (X i) (b.run (cost i)) := by
  let f := inc.sup step
  let g := f.after f
  have lift (m : Nat) (i : I) (h : rank i < m) (b : Nat) (l : cost i ≤ b) :
      Achieves (X i) (g.iter m b) := by
    induction m generalizing i b with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ m ih =>
      have swap : g.iter m (f.run b) = f.run (g.iter m b) := by
        clear ih h
        induction m with
        | zero => rfl
        | succ m p => exact congrArg g.run p
      have old : cost i ≤ g.iter m (f.run b) :=
        Nat.le_trans l (Nat.le_trans (f.grow _) (g.iterGrow _ _))
      have next := rule i _ old (fun j c =>
        ih j (Nat.lt_of_lt_of_le (smaller i j c) (Nat.le_of_lt_succ h)) _
          (Nat.le_trans (growth i j c) (Nat.le_trans (inc.mono l) (Nat.le_max_left ..))))
      rw [swap] at next
      exact next.mono (Nat.le_max_right ..)
  exact ⟨g.repeatAt .same .next,fun i => lift _ i (Nat.lt_succ_of_le (r i)) _ (Nat.le_refl _)⟩

theorem stepFamilies (cost : I → Nat) (child : I → I → Prop) (X : I → Formula n) (P : I → Prop)
    (prove : ∀ x : Aux.F → I, (∀ A, P (x A)) → Below (fun A => cost (x A)) →
      (∀ y : Aux.F → I, (∀ A, child (x A) (y A)) → Der (fun A => X (y A))) →
      Der (fun A => X (x A))) :
    ∃ f, ∀ i, P i → StepBound cost child X f i := by
  let J := {p : I × Nat // P p.1 ∧ cost p.1 ≤ p.2 ∧ ∀ j, child p.1 j → Achieves (X j) p.2}
  obtain ⟨f,hf⟩ := uniformDer (I := J) (fun p => p.val.2) (fun p => X p.val.1) (by
    intro x hx
    apply prove (fun A => (x A).val.1) (fun A => (x A).property.1)
      (hx.congr (fun A => (x A).property.2.1))
    intro y hy
    exact Achieves.family (fun A => (x A).property.2.2 _ (hy A)) hx)
  exact ⟨f,fun i hi b l h => hf ⟨(i,b),hi,l,h⟩⟩

end TimeTravelZF.Arithmetic.Certificate.Majorant
