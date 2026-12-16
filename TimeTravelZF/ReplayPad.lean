import TimeTravelZF.ReplayStart

/-! Every purely structural transition still pays for one game move.
Prepare the child on the old board and then transport its entire context
along an ordinary single draw. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

variable {N pc : Nat} {L : Ledger} {s : State} {moves : List Move}
    {P : List Site} {special : EntryTest} {A B : F} {t : Tree} {Γ Δ : Ctx}
    {w : Frame} {xs : Slots}

structure Pending (P : List Site) (special : EntryTest) (N : Nat) (L : Ledger)
    (s : State) (t : Tree) (Γ : Ctx) (w : Frame) (xs : Slots) (pc : Nat) : Prop where
  checked : t.check w.reps.length w.nums.length Γ = true
  placed : ∃ a b : List Site, a.length = pc ∧
    P = a ++ (sites t w.reps.length w.nums.length Γ ++ b)
  room : 6 + 4*height t ≤ s.now.budget
  fit : FitsFrame s w Γ
  typed : xs.map Prod.fst = types s w Γ
  valid : Holds N (entry P special) L s xs

def padMove (N : Nat) (moves : List Move) : Move :=
  .draw (retained N (seed N) moves 0) 1

theorem Pending.step (h : Pending P special N L s t Γ w xs pc)
    (clear : s.now.pointer = none) (ok : run N (seed N) moves = some s) :
    ∃ u, run N (seed N) (moves ++ [padMove N moves]) = some u ∧
      Active P special N L u t Γ w (moveSlots u id xs) pc := by
  have budget := h.room
  obtain ⟨u,drawn,count,pin⟩ :=
    Regularity.ordinary (Regularity.seed_base ok) (by omega) N 1 (by decide)
  have play : run N (seed N) (moves ++ [padMove N moves]) = some u := by
    simp [run_append,ok,padMove,run,Game.step,drawn]
  have maps := fun r => Passage.of_draw drawn r
  refine ⟨u,play,h.checked,h.placed,by omega,pin.trans clear,h.fit.keep (maps 0),?_,
    h.valid.allGrades maps (saturated_run ok) (saturated_run play) (Extends.refl L)⟩
  have aux : (moveSlots u id xs).map Prod.fst =
      (xs.map Prod.fst).map (Body.send (point u.now ∘ id)) := by
    simp only [moveSlots,List.map_map]; rfl
  rw [aux,h.typed,types,types,List.map_map]
  apply List.map_congr_left
  intro C mem
  exact send_onBoard (maps 0).toGraded (saturated_run ok) (saturated_run play)
    C w.rep w.nums (h.fit.bound mem)

theorem keepStep (ok : run N (seed N) moves = some s)
    (h : Active P special N L s (.keep Δ t) Γ w xs pc) :
    ∃ ys u, selectEvidence Γ Δ xs = some ys ∧
      run N (seed N) (moves ++ [padMove N moves]) = some u ∧
      Active P special N L u t Δ w (moveSlots u id ys) pc := by
  have checked := h.checked
  simp only [Tree.check,Bool.and_eq_true] at checked
  obtain ⟨ys,read,typed,valid⟩ := selectSlots h.typed h.valid checked.1
  have room := h.room
  rw [height] at room
  have pending : Pending P special N L s t Δ w ys pc :=
    ⟨checked.2,h.placed,by omega,⟨h.fit.1,fun C mem =>
      h.fit.2 C (selectable_iff.mp checked.1 C mem)⟩,typed,valid⟩
  obtain ⟨u,play,next⟩ := pending.step h.clear ok
  exact ⟨ys,u,read,play,next⟩

def unpack (Γ : Ctx) (A B : F) (xs : Slots) : Option Slots := do
  let (.conj a b,.pair l r) ← xs[slot (.conj A B) Γ]? | none
  return (a,l) :: (b,r) :: xs

theorem unpackStep (ok : run N (seed N) moves = some s)
    (h : Active P special N L s (.unpack A B t) Γ w xs pc) :
    ∃ ys u, unpack Γ A B xs = some ys ∧
      run N (seed N) (moves ++ [padMove N moves]) = some u ∧
      Active P special N L u t (A :: B :: Γ) w (moveSlots u id ys) pc := by
  have checked := h.checked
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at checked
  obtain ⟨e,read,valid⟩ := slotEvidence h.typed h.valid checked.1
  let inst := onBoard s.now w.rep w.nums
  change Valid N _ L s (.conj (inst A) (inst B)) e at valid
  cases valid with
  | @conj _ _ _ _ l r left right =>
    let ys : Slots := (inst A,l) :: (inst B,r) :: xs
    have room := h.room
    rw [height] at room
    have fits := h.fit.2 _ checked.1
    simp only [F.obj,F.num,Nat.max_le] at fits
    have pending : Pending P special N L s t (A :: B :: Γ) w ys pc := by
      refine ⟨checked.2,h.placed,by omega,⟨h.fit.1,?_⟩,?_,?_⟩
      · intro C mem
        simp only [List.mem_cons] at mem
        rcases mem with rfl | rfl | old
        · exact ⟨fits.1.1,fits.2.1⟩
        · exact ⟨fits.1.2,fits.2.2⟩
        · exact h.fit.2 _ old
      · simp only [ys,List.map_cons,h.typed,types,inst]
      · intro x mem
        simp only [ys,List.mem_cons] at mem
        rcases mem with rfl | rfl | old
        · exact left
        · exact right
        · exact h.valid _ old
    obtain ⟨u,play,next⟩ := pending.step h.clear ok
    exact ⟨ys,u,by rw [unpack,read]; rfl,play,next⟩

end TimeTravelZF.Aux.Replay
