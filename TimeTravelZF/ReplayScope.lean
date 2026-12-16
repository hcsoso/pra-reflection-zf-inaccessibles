import TimeTravelZF.ReplayPad

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

theorem objShift (A : F) (σ : Nat → Nat) (h : ∀ i, σ i ≤ i+1) :
    (A.rename σ).obj ≤ A.obj+1 ∧ (A.rename σ).num = A.num := by
  induction A generalizing σ with
  | eq i j | mem i j | prec i j =>
    have := h i
    have hj := h j
    simp [F.rename,F.obj,F.num] <;> omega
  | roof i | bank i | row _ i =>
    have := h i
    simp [F.rename,F.obj,F.num] <;> omega
  | numEq | lt => simp [F.rename,F.obj,F.num]
  | neg _ ih | exN _ ih =>
    have := ih σ h
    simp [F.rename,F.obj,F.num] <;> omega
  | conj _ _ l r =>
    have := l σ h
    have hr := r σ h
    simp [F.rename,F.obj,F.num] <;> omega
  | ex _ ih =>
    have hh : ∀ i, ZF.up σ i ≤ i+1 := by
      intro i
      cases i with
      | zero => exact Nat.zero_le _
      | succ i => exact Nat.succ_le_succ (h i)
    have := ih _ hh
    simp [F.rename,F.obj,F.num] <;> omega

theorem termShift (a : Num) (σ : Nat → Num) (h : ∀ i, width (σ i) ≤ i+2) :
    width (subTerm σ a) ≤ width a+1 := by
  induction a with
  | var i => exact h i
  | _ => simp only [subTerm,width] <;> omega

theorem numShift (A : F) (σ : Nat → Num) (h : ∀ i, width (σ i) ≤ i+2) :
    (A.substN σ).obj = A.obj ∧ (A.substN σ).num ≤ A.num+1 := by
  induction A generalizing σ with
  | eq | mem | prec | roof | bank => simp [F.substN,F.obj,F.num]
  | row a i => exact ⟨rfl,termShift a σ h⟩
  | numEq a b | lt a b =>
    have := termShift a σ h
    have hb := termShift b σ h
    simp [F.substN,F.obj,F.num] <;> omega
  | neg _ ih | ex _ ih =>
    have := ih σ h
    simp [F.substN,F.obj,F.num] <;> omega
  | conj _ _ l r =>
    have := l σ h
    have hr := r σ h
    simp [F.substN,F.obj,F.num] <;> omega
  | exN _ ih =>
    have hh : ∀ i, width (under σ i) ≤ i+2 := by
      intro i
      cases i with
      | zero => exact Nat.le_succ _
      | succ i => exact widthNext _ (h i)
    have := ih _ hh
    simp [F.substN,F.obj,F.num] <;> omega

def Frame.objCons (w : Frame) (v : Nat) := {w with reps := v :: w.reps}
def Frame.numCons (w : Frame) (v : Nat) := {w with nums := v :: w.nums}

theorem objEnv (s : State) (w : Frame) (v : Nat) :
    point s.now ∘ (w.objCons v).rep = ZF.push (point s.now v) (point s.now ∘ w.rep) := by
  funext i
  cases i <;> rfl

theorem types_obj (s : State) (w : Frame) (v : Nat) (Γ : Ctx) :
    types s (w.objCons v) (Γ.map F.lift) = types s w Γ := by
  rw [types,types,List.map_map]
  apply List.map_congr_left
  intro A _
  change actual (point s.now ∘ (w.objCons v).rep) w.nums A.lift = _
  rw [objEnv,actual_lift]
  rfl

theorem types_num (s : State) (w : Frame) (v : Nat) (Γ : Ctx) :
    types s (w.numCons v) (Γ.map F.liftN) = types s w Γ := by
  rw [types,types,List.map_map]
  apply List.map_congr_left
  intro A _
  exact actual_liftN (point s.now ∘ w.rep) w.nums v A

end TimeTravelZF.Aux.Replay
