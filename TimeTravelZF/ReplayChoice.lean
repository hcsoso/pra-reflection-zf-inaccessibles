import TimeTravelZF.ReplayCall

/-! The draw for a choice makes two copies of the incoming context.
One is saved before the second roof. The other accompanies the new
denial on the current board. No test of the chosen formula occurs. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

variable {N x : Nat} {check : EntryTest} {L : Ledger} {s u : State} {xs : Slots}
  {moves : List Move} {w : Frame}

def page (N : Nat) (s : State) (x : Nat) := roofs N 1 (Minimum.start N s x 0)

def denial (N : Nat) (s : State) (x : Nat) (w : Frame) (xs : Slots) :=
  let y := s.now.dots.length+2
  Evidence.saved y (y+1) w (moveSlots (page N s x) id xs)

def choose (N : Nat) (s : State) (x : Nat) (w : Frame) (xs : Slots) :
    Option (State × Slots) := do
  let u ← draw N s x 2
  return (u,(Body.neg (w.expected u id),denial N s x w xs) :: moveSlots u id xs)

private theorem passBirth (s : State) (N r : Nat) (base : Option Nat) :
    Passage s (s.birth N base) id r := by
  refine ⟨Graded.of_preserves (Regularity.preserves_birth s N base) r,?_⟩
  intro i p hp
  simp only [State.birth,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).choose,hp]

theorem page_pass (N : Nat) (s : State) (x r : Nat) : Passage s (page N s x) id r := by
  let first := {s with now := {s.now with
    budget := if s.now.budget == 1 then N else s.now.budget-1
    pointer := if s.now.budget == 1 then some x else s.now.pointer}}
  have c : Passage s first id r :=
    ⟨Graded.of_preserves (a := s.now) (b := first.now) ⟨Nat.le_refl _,fun h => h,fun _ _ h => h,fun _ _ h => h⟩ r,fun h => h⟩
  let next := first.birth N (some x)
  let last := next.birth N (some first.now.dots.length)
  have h := ((c.comp (passBirth first N r (some x))).comp
    (passBirth next N r (some first.now.dots.length))).comp (passBirth last N r none)
  simp only [Nat.min_self] at h
  exact h

theorem page_controls (room : 1 < s.now.budget) (N x : Nat) :
    (page N s x).now.budget = s.now.budget-1 ∧
    (page N s x).now.pointer = s.now.pointer := by
  have diff : s.now.budget ≠ 1 := by omega
  simp [page,roofs,Minimum.start,inserts,State.birth,diff]

structure Prepared (s : State) (w : Frame) : Prop where
  width : w.hole.obj ≤ w.reps.length
  nums : w.hole.num ≤ w.nums.length
  bound : ∀ i, i < w.hole.obj → w.rep i < s.now.dots.length

theorem choose_correct (ok : run N (seed N) moves = some s)
    (base : Regularity.Base s.now x) (room : 1 < s.now.budget)
    (credits : sourceGrade w.hole + 1 ≤ N)
    (ready : Prepared s w) (old : Holds N check L s xs)
    (gate : check (page N s x) L w ((moveSlots (page N s x) id xs).map Prod.fst) = true) :
    ∃ u, choose N s x w xs =
        some (u,(Body.neg (w.expected u id),denial N s x w xs) :: moveSlots u id xs) ∧
      run N (seed N) (moves ++ [.draw x 2]) = some u ∧
      u.now.budget = s.now.budget-1 ∧ u.now.pointer = s.now.pointer ∧
      Holds N check L u ((Body.neg (w.expected u id),denial N s x w xs) ::
        moveSlots u id xs) := by
  obtain ⟨u,drawn,counter,pin⟩ := Regularity.ordinary base room N 2 (by decide)
  have play : run N (seed N) (moves ++ [.draw x 2]) = some u := by
    simp [run_append,ok,run,step,drawn]
  let b : Batch N := ⟨moves,s,u,x,0,0,ok,drawn,Nat.le_refl _⟩
  have first : b.first = s.now.dots.length+2 := by
    change Minimum.slot (Minimum.start N s x 0) 0 = _
    rw [Minimum.start_slot]
  have maps := fun r => Passage.of_draw drawn r
  have saved := old.allGrades (page_pass N s x) (saturated_run ok) (frozenSat b) (Extends.refl L)
  have live := old.allGrades maps (saturated_run ok) (saturated_run play) (Extends.refl L)
  have fits : Ready b u id w := by
    refine ⟨ready.width,ready.nums,?_,fun i hi => (maps 0).toGraded.valid (ready.bound i hi)⟩
    intro i hi
    rw [first]
    exact Nat.lt_of_lt_of_le (ready.bound i hi) (Nat.le_add_right _ _)
  obtain ⟨p,full⟩ := b.fresh
  have paid : sourceGrade w.hole + 1 ≤ p.travel.key.credit := by rw [full]; exact credits
  have record := Valid.ret (check := check) (deps := moveSlots (page N s x) id xs)
    p (Extends.refl L) fits paid gate saved
  rw [first] at record
  refine ⟨u,by simp [choose,drawn],play,counter,pin,?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | h
  · exact record
  · exact live _ h

end TimeTravelZF.Aux.Replay
