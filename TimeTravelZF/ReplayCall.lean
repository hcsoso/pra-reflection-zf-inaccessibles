import TimeTravelZF.ReplayTransport

/-! A call reads a move and all resumed evidence from finite data. The
witness to the old draw is used in the correctness proof alone. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

abbrev Slots := List (Body × Evidence)

def Holds (N : Nat) (check : EntryTest) (L : Ledger) (s : State) (xs : Slots) :=
  ∀ x ∈ xs, Valid N check L s x.1 x.2

def moveSlots (u : State) (g : Nat → Nat) (xs : Slots) : Slots :=
  xs.map fun (A,e) => (A.send (point u.now ∘ g),e.send g)

variable {N : Nat} {check : EntryTest} {L K : Ledger} {s u : State} {xs : Slots}
  {moves : List Move} {f : Nat → Nat} {b : Batch N} {w : Frame}

theorem Holds.allGrades (h : Holds N check K s xs) (maps : ∀ r, Passage s u f r)
    (sa : s.now.Saturated) (sb : u.now.Saturated) (ext : Extends K L) :
    Holds N check L u (moveSlots u f xs) := by
  intro x hx
  obtain ⟨⟨A,e⟩,mem,rfl⟩ := List.mem_map.mp hx
  exact (h _ mem).transport (maps A.grade) sa sb ext (Nat.le_refl _)

theorem frozenSat (b : Batch N) : b.frozen.now.Saturated := by
  rw [Batch.frozen,Minimum.roofs_succ]
  simp only [Board.Saturated,State.birth,List.length_append,List.length_cons,List.length_nil]
  exact ⟨_,_,rfl⟩

structure Resumption where
  move : Move
  out : State
  frame : Frame
  inputs : Slots

def call (N : Nat) (s : State) (denial arg : Evidence) : Option Resumption := do
  let .saved y t w deps := denial | none
  let mark ← s.now.dots[t]?
  let width := mark.hist.length
  let action := Move.trip y t y t (width-1)
  let out ← step N s action
  let input := (w.expected out id,arg.send (width + ·))
  return ⟨action,out,w,input :: moveSlots out id deps⟩

/-- The frozen entry has passed its metadata test. Its controls are
restored, and all slots including the new head have evidence on the
output board. No hypothesis about the future of the instruction occurs. -/
structure Delivered (N : Nat) (check : EntryTest) (L : Ledger)
    (moves : List Move) (c : Resumption) : Prop where
  legal : run N (seed N) (moves ++ [c.move]) = some c.out
  inputs : Holds N check L c.out c.inputs
  origin : ∃ (b : Batch N) (K : Ledger) (deps : Slots) (v : Evidence),
    Extends K L ∧ check b.frozen K c.frame (deps.map Prod.fst) = true ∧
    c.out.now.budget = b.frozen.now.budget ∧ c.out.now.pointer = b.frozen.now.pointer ∧
    (∀ r, Passage b.frozen c.out id r) ∧
    c.inputs = (c.frame.expected c.out id,v) :: moveSlots c.out id deps

theorem deliver (p : b.Saved s f) (ok : run N (seed N) moves = some s)
    (inc : Extends K L) (ready : Ready b s f w)
    (paid : sourceGrade w.hole + 1 ≤ p.travel.key.credit)
    (entry : check b.frozen K w (xs.map Prod.fst) = true)
    (old : Holds N check K b.frozen xs) {arg : Evidence}
    (input : Valid N check L s (w.expected s f) arg) :
    ∃ c, call N s (.saved (f b.first) (f (b.first+1)) w xs) arg = some c ∧
      Delivered N check L moves c := by
  obtain ⟨play,past,ct,pin,future,_⟩ := Batch.enter p ok paid
  have sa := saturated_run ok
  have sb := saturated_run play
  have deps := old.allGrades past (frozenSat b) sb inc
  have argOK := input.transport future sa sb (Extends.refl _) (by rw [Frame.grade]; exact Nat.le_refl _)
  have matchHole : (w.expected s f).send (point p.travel.out.now ∘ p.travel.shift) =
      w.expected p.travel.out id := by
    rw [ready.send future sa sb]
    exact (returnInstance p ok paid w.hole w.rep (f ∘ w.rep) w.nums ready.early
      (fun i hi => sa.refl (ready.live i hi))).symm
  rw [matchHole] at argOK
  let action := Move.trip (f b.first) (f (b.first+1)) (f b.first) (f (b.first+1)) b.first
  have exec : step N s action = some p.travel.out := by
    rw [run_append,ok] at play
    change ((step N s action).bind fun next => some next) = some p.travel.out at play
    cases h : step N s action <;> rw [h] at play <;> exact play
  have mark : s.now.dots[f (b.first+1)]? = some p.travel.mark := p.travel.markAt
  have size : p.travel.mark.hist.length = b.first+1 := by
    rw [p.mark,List.length_map,List.length_range]; rfl
  have width : b.first+1 = p.travel.past.dots.length := by
    rw [p.page,Minimum.roofs_width]
    simp [Batch.first,Minimum.slot,Nat.add_assoc]
  let c : Resumption := ⟨action,p.travel.out,w,
    (w.expected p.travel.out id,arg.send p.travel.shift) :: moveSlots p.travel.out id xs⟩
  refine ⟨c,?_,play,?_,b,K,xs,_,inc,entry,ct,pin,past,rfl⟩
  · simp only [call,mark,bind,Option.bind,size,Nat.add_sub_cancel]
    unfold action at exec
    rw [exec]
    have shift : (fun i => b.first + 1 + i) = p.travel.shift := by rw [width]; rfl
    simp only [shift]
    rfl
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact argOK
    · exact deps _ h

theorem call_correct {A : Body} {denial arg : Evidence}
    (ok : run N (seed N) moves = some s) (no : Valid N check L s (.neg A) denial)
    (yes : Valid N check L s A arg) :
    ∃ c, call N s denial arg = some c ∧ Delivered N check L moves c := by
  cases no with
  | ret p inc ready paid entry slots => exact deliver p ok inc ready paid entry slots yes

end TimeTravelZF.Aux.Replay
