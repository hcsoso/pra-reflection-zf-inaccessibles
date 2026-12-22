import TimeTravelZF.CertificateSessionMinimumMajorantPaid

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant

open Coding Aux.Replay.Numeric PRLogic PRA

/-- A uniform bound follows from stability under all bounded input families.
The test family may encode a program number alongside the input's own cost. -/
theorem uniformBound {I : Type} (cost : I → Nat) (W : I → Nat → Prop)
    (families : ∀ x : Aux.F → I, Below (fun A => cost (x A)) →
      ∃ w : Aux.F → Nat, Below w ∧ ∀ A, W (x A) (w A)) :
    ∃ b : Bound, ∀ i, ∃ z, z ≤ b.run (cost i) ∧ W i z := by
  classical
  apply Classical.byContradiction
  intro fail
  let overhead (f : Bound) := square.after (square.after (.floor (program f.code)))
  have lack (f : Bound) : ∃ i, ¬ ∃ z, z ≤ f.run ((overhead f).run (cost i)) ∧ W i z :=
    Classical.not_forall.mp (fun h => fail ⟨f.after (overhead f),h⟩)
  let bad (f : Bound) := Classical.choose (lack f)
  let test (f : Bound) := Aux.F.eq (program f.code) (cost (bad f))
  let pick (A : Aux.F) := if h : ∃ f, test f = A then Classical.choose h else Bound.same
  have hit (f : Bound) : test (pick (test f)) = test f := by
    have h : ∃ g, test g = test f := ⟨f,rfl⟩
    simp only [pick,dite_eq_left h]
    exact Classical.choose_spec h
  have small : Below (fun A => cost (bad (pick A))) := by
    refine ⟨.floor (cost (bad .same)),fun A => ?_⟩
    by_cases h : ∃ g, test g = A
    · obtain ⟨g,rfl⟩ := h
      have e := (Aux.F.eq.inj (hit g)).2
      dsimp only
      rw [e]
      exact Nat.le_trans (Nat.le_trans (right_le_pair ..) (Nat.le_of_lt right)) (Nat.le_max_right ..)
    · simp only [pick,dite_eq_right h]
      exact Nat.le_max_left ..
  obtain ⟨w,⟨f,hf⟩,hw⟩ := families (fun A => bad (pick A)) small
  let g := pick (test f)
  have e : g.code = f.code := programUnique _ _ (Aux.F.eq.inj (hit f)).1
  have r (n : Nat) : f.run n = g.run n := by rw [← f.correct,← g.correct,e]
  have le : formulaCode (test g) ≤ (overhead g).run (cost (bad g)) := by
    apply below (Nat.zero_le _)
    exact Nat.le_trans (Nat.le_succ _) (below (Nat.le_max_left ..) (Nat.le_max_right ..))
  have b := hf (test f)
  rw [r,← show test g = test f from hit f] at b
  apply Classical.choose_spec (lack g)
  exact ⟨w (test f),Nat.le_trans (by rw [← show test g = test f from hit f]; exact b) (g.mono le),hw _⟩

theorem uniformDer {I : Type} {n : Nat} (cost : I → Nat) (X : I → Formula n)
    (families : ∀ x : Aux.F → I, Below (fun A => cost (x A)) → Der (fun A => X (x A))) :
    ∃ b : Bound, ∀ i, ∃ p : Proof [] (X i), arithmetic p ≤ b.run (cost i) := by
  have h := uniformBound cost (fun i z => ∃ p : Proof [] (X i), arithmetic p = z) (by
    intro x hx
    obtain ⟨q,hq⟩ := families x hx
    exact ⟨_,hq,fun A => ⟨q A,rfl⟩⟩)
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun i => ?_⟩
  obtain ⟨z,hz,p,rfl⟩ := hb i
  exact ⟨p,hz⟩

end TimeTravelZF.Arithmetic.Certificate.Majorant
