import TimeTravelZF.CertificateSessionMinimumMajorantRowsRec

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant.NumLift
open Coding Aux.Replay.Numeric PRLogic PRA
variable {V : Type} {n : Nat}

abbrev Size (u : Aux.F → Aux.Num) := Below (fun A => (u A).code)

structure Rules (cost : V → Nat) (X : Aux.Num → V → Formula n) : Prop where
  var : ∀ (i : Aux.F → Nat) (v : Aux.F → V), Below i → Below (fun A => cost (v A)) →
    Der (fun A => X (.var (i A)) (v A))
  zero : ∀ v : Aux.F → V, Below (fun A => cost (v A)) → Der (fun A => X .zero (v A))
  succ : ∀ (u : Aux.F → Aux.Num) (v : Aux.F → V), Size u → Below (fun A => cost (v A)) →
    Der (fun A => X (u A) (v A)) → Der (fun A => X (.succ (u A)) (v A))
  add : ∀ (u w : Aux.F → Aux.Num) (v : Aux.F → V), Size u → Size w → Below (fun A => cost (v A)) →
    Der (fun A => X (u A) (v A)) → Der (fun A => X (w A) (v A)) →
    Der (fun A => X (.add (u A) (w A)) (v A))
  mul : ∀ (u w : Aux.F → Aux.Num) (v : Aux.F → V), Size u → Size w → Below (fun A => cost (v A)) →
    Der (fun A => X (u A) (v A)) → Der (fun A => X (w A) (v A)) →
    Der (fun A => X (.mul (u A) (w A)) (v A))

def tag : Aux.Num → Nat
  | .var _ => 0
  | .zero => 1
  | .succ _ => 2
  | .add .. => 3
  | .mul .. => 4

def child (i j : Aux.Num × V) := j.1.code < i.1.code ∧ j.2 = i.2
def measure (cost : V → Nat) (i : Aux.Num × V) := max i.1.code (cost i.2)
def target (X : Aux.Num → V → Formula n) (i : Aux.Num × V) := X i.1 i.2

theorem Rules.atTag {cost : V → Nat} {X : Aux.Num → V → Formula n} (h : Rules cost X) (j : Nat) :
    ∃ f, ∀ i : Aux.Num × V, tag i.1 = j → StepBound (measure cost) child (target X) f i := by
  apply stepFamilies (measure cost) child (target X) (fun d => tag d.1 = j)
  intro d eq hd ih
  let v A := (d A).2
  have c : Below (fun A => cost (v A)) := hd.congr (fun _ => Nat.le_max_right ..)
  have a : Size (fun A => (d A).1) := hd.congr (fun _ => Nat.le_max_left ..)
  have kid (u : Aux.F → Aux.Num) (he : ∀ A, (u A).code < (d A).1.code) :
      Size u ∧ Der (fun A => X (u A) (v A)) :=
    ⟨a.congr (fun A => Nat.le_of_lt (he A)),ih (fun A => (u A,v A)) (fun A => ⟨he A,rfl⟩)⟩
  have upper : j ≤ 4 := by
    rw [← eq (.roof 0)]
    cases (d (.roof 0)).1 <;> simp only [tag] <;> decide
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · have p (A : Aux.F) : ∃ i, (d A).1 = .var i := by
      have t := eq A
      revert t; cases (d A).1 <;> intro t <;> simp only [tag] at t <;> first | contradiction | exact ⟨_,rfl⟩
    let i A := Classical.choose (p A)
    have e (A : Aux.F) : (d A).1 = .var (i A) := Classical.choose_spec (p A)
    have b : Below i := a.congr (fun A => by dsimp only; rw [e]; exact Nat.le_of_lt right)
    simp only [target,e]
    exact h.var i v b c
  · have e (A : Aux.F) : (d A).1 = .zero := by
      have t := eq A
      revert t; cases (d A).1 <;> intro t <;> simp only [tag] at t <;> first | contradiction | rfl
    simp only [target,e]
    exact h.zero v c
  · have p (A : Aux.F) : ∃ i, (d A).1 = .succ i := by
      have t := eq A
      revert t; cases (d A).1 <;> intro t <;> simp only [tag] at t <;> first | contradiction | exact ⟨_,rfl⟩
    let u A := Classical.choose (p A)
    have e (A : Aux.F) : (d A).1 = .succ (u A) := Classical.choose_spec (p A)
    have k := kid u (fun A => by rw [e]; exact right)
    simp only [target,e]
    exact h.succ u v k.1 c k.2
  · have p (A : Aux.F) : ∃ i : Aux.Num × Aux.Num, (d A).1 = .add i.1 i.2 := by
      have t := eq A
      revert t; cases (d A).1 <;> intro t <;> simp only [tag] at t <;> first | contradiction | exact ⟨(_,_),rfl⟩
    let u A := (Classical.choose (p A)).1
    let w A := (Classical.choose (p A)).2
    have e (A : Aux.F) : (d A).1 = .add (u A) (w A) := Classical.choose_spec (p A)
    have l := kid u (fun A => by rw [e]; exact Nat.lt_of_le_of_lt (left_le_pair ..) right)
    have r := kid w (fun A => by rw [e]; exact Nat.lt_of_le_of_lt (right_le_pair ..) right)
    simp only [target,e]
    exact h.add u w v l.1 r.1 c l.2 r.2
  · have p (A : Aux.F) : ∃ i : Aux.Num × Aux.Num, (d A).1 = .mul i.1 i.2 := by
      have t := eq A
      revert t; cases (d A).1 <;> intro t <;> simp only [tag] at t <;> first | contradiction | exact ⟨(_,_),rfl⟩
    let u A := (Classical.choose (p A)).1
    let w A := (Classical.choose (p A)).2
    have e (A : Aux.F) : (d A).1 = .mul (u A) (w A) := Classical.choose_spec (p A)
    have l := kid u (fun A => by rw [e]; exact Nat.lt_of_le_of_lt (left_le_pair ..) right)
    have r := kid w (fun A => by rw [e]; exact Nat.lt_of_le_of_lt (right_le_pair ..) right)
    simp only [target,e]
    exact h.mul u w v l.1 r.1 c l.2 r.2

theorem Rules.derive {cost : V → Nat} {X : Aux.Num → V → Formula n} (h : Rules cost X)
    (u : Aux.F → Aux.Num) (v : Aux.F → V) (hu : Size u) (hv : Below (fun A => cost (v A))) :
    Der (fun A => X (u A) (v A)) := by
  have first (m : Nat) : ∃ f, ∀ i : Aux.Num × V, tag i.1 ≤ m → StepBound (measure cost) child (target X) f i := by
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
  obtain ⟨f,hf⟩ := first 4
  have grow (i j : Aux.Num × V) (h : child i j) : measure cost j ≤ Bound.same.run (measure cost i) := by
    unfold measure
    rw [h.2]
    exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_of_lt h.1) (Nat.le_max_left ..),Nat.le_max_right ..⟩
  obtain ⟨b,hb⟩ := inductionBound (measure cost) (fun i => i.1.code) child (target X)
    (fun _ => Nat.le_max_left ..) (fun _ _ h => h.1) .same grow f
    (fun i => hf i (by cases i.1 <;> simp only [tag] <;> decide))
  exact Achieves.family (fun A => hb (u A,v A)) ((hu.envelope hv).apply b)

end TimeTravelZF.Arithmetic.Certificate.Majorant.NumLift
