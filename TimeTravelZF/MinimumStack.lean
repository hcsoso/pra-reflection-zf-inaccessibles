import TimeTravelZF.MinimumGate

/-! Page j ends at roof j. The new denial uses the pair j,j+1,
so it first becomes available on page j+1. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Least
open Game

def layer (N : Nat) (b : State) (j : Nat) := roofs N (j+1) b

def stack (N : Nat) (b : State) (w : Frame) (A : F) (d : Evidence) : Nat → Slots
  | 0 => [((goal (layer N b 0) w A).neg,d.send id)]
  | j+1 =>
    let prev := stack N b w A d j
    let u := layer N b (j+1)
    let y := Minimum.slot b j
    moveSlots u id prev ++
      [((question u w A j).neg,.saved y (y+1) (frame w A j) prev)]

variable {P : List Site} {N j k x : Nat} {s u : State} {w : Frame} {L : Ledger}
    {A : F} {d : Evidence} {moves : List Move}

theorem layer_sat (N : Nat) (b : State) (j : Nat) : (layer N b j).now.Saturated := by
  rw [layer,Minimum.roofs_succ]
  simp only [Board.Saturated,State.birth,List.length_append,List.length_singleton]
  exact ⟨_,_,rfl⟩

theorem layer_step (N : Nat) (b : State) (j r : Nat) :
    Passage (layer N b j) (layer N b (j+1)) id r := by
  rw [layer,layer,Minimum.roofs_succ N (j+1)]
  exact birth_pass _ _ _ _

theorem inserts_pass (N n x : Nat) (s : State) (r : Nat) :
    Passage s (inserts N n x s) id r := by
  induction n generalizing s x with
  | zero => exact ⟨Graded.refl _ _,fun h => h⟩
  | succ n ih =>
    have pass := (birth_pass N s (some x) r).comp (ih s.now.dots.length (s.birth N (some x)))
    rw [Nat.min_self] at pass
    exact pass

theorem to_layer (N x k j : Nat) (s : State) (r : Nat) :
    Passage s (layer N (Minimum.start N s x k) j) id r := by
  have ins := (paid_pass N s x r).comp (inserts_pass N (k+2) x (paidBoard N s x) r)
  rw [Nat.min_self] at ins
  have pass := ins.comp (roof_pass N (j+1) (Minimum.start N s x k) r)
  rw [Nat.min_self] at pass
  exact pass

theorem stack_correct (ok : run N (seed N) moves = some s)
    (drawn : draw N s x (k+2) = some u) (fit : Fits s w A)
    (deny : Valid N (check P N) L s (goal s w A).neg d)
    (bound : j ≤ k+1) :
    let b := Minimum.start N s x k
    let xs := stack N b w A d j
    xs.map Prod.fst = expected (layer N b j) w A j ∧
      Holds N (check P N) L (layer N b j) xs := by
  let b := Minimum.start N s x k
  induction j with
  | zero =>
    have pass := to_layer N x k 0 s (goal s w A).neg.grade
    have val := deny.transport pass (saturated_run ok) (layer_sat N b 0) (Extends.refl L)
      (Nat.le_refl _)
    unfold goal at val
    rw [Body.send,send_onBoard pass.toGraded (saturated_run ok) (layer_sat N b 0) _ _ _
      (by rw [(dimensions A).2.2]; exact fit.bound)] at val
    refine ⟨rfl,?_⟩
    intro p hp
    simp only [stack,List.mem_singleton] at hp
    subst p
    exact val
  | succ j ih =>
    have small : j ≤ k := by omega
    obtain ⟨typed,valid⟩ := ih (by omega)
    let batch : Batch N := ⟨moves,s,u,x,k,j,ok,drawn,small⟩
    let prev := stack N b w A d j
    have old := fit.keep (to_layer N x k j s 0)
    have maps := layer_step N b j
    have sa := layer_sat N b j
    have sb := layer_sat N b (j+1)
    have copied := valid.allGrades maps sa sb (Extends.refl L)
    have typesOK := old.image (maps 0) sa sb typed
    have objWidth : (smaller A).obj ≤ w.reps.length := by
      rw [(dimensions A).1]; exact fit.scopeOK.1
    have nums : (smaller A).num ≤ w.nums.length + 1 := by
      have n := fit.scopeOK.2
      simp only [smaller,F.num,width]
      have shift := (numShift A (under nextVar) (by
        intro i
        cases i with
        | zero => exact Nat.le_succ _
        | succ => exact Nat.le_refl _)).2
      omega
    have early (i : Nat) (hi : i < (smaller A).obj) : w.rep i < batch.first := by
      rw [(dimensions A).1] at hi
      change w.rep i < Minimum.slot (Minimum.start N s x k) j
      rw [Minimum.start_slot]
      have lt := fit.bound i hi
      omega
    have ready : Ready batch (layer N b (j+1)) id (frame w A j) := by
      refine ⟨objWidth,nums,early,?_⟩
      intro i hi
      apply (to_layer N x k (j+1) s 0).toGraded.valid
      apply fit.bound
      exact (dimensions A).1 ▸ (show i < (smaller A).obj from hi)
    obtain ⟨pair,_,full⟩ := Minimum.pair_of_intact (j := j)
      (Minimum.intact_roofs N b (Nat.le_refl (j+2))) (Nat.le_refl _)
    have paid : sourceGrade (frame w A j).hole + 1 ≤ pair.travel.key.credit := by
      have cap := deny.denialGrade (caps_run ok).1
      unfold goal onBoard actual at cap
      rw [grade_close,(grades A).2] at cap
      rw [full]
      change sourceGrade (smaller A)+1 ≤ N
      rw [(grades A).1]
      omega
    have record := Valid.ret (b := batch) (w := frame w A j) (deps := prev)
      pair (Extends.refl L) ready paid (old.accept typed) valid
    constructor
    · rw [stack,List.map_append,typesOK,expected,expected,List.range_succ,List.map_append]
      rfl
    · intro p hp
      rw [stack,List.mem_append,List.mem_singleton] at hp
      rcases hp with before | rfl
      · exact copied _ before
      · exact record

end TimeTravelZF.Aux.Replay.Least
