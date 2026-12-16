import TimeTravelZF.ReplayScope

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

variable {N pc : Nat} {L : Ledger} {s : State} {moves : List Move}
    {P : List Site} {special : EntryTest} {A : F} {t : Tree} {Γ : Ctx}
    {w : Frame} {xs : Slots}

def takeObject (s : State) (Γ : Ctx) (A : F) (xs : Slots) : Option (Nat × Slots) := do
  let (.ex B,.witness v e) ← xs[slot A.ex Γ]? | none
  return (v,(B.openObj 0 (point s.now v),e) :: xs)

theorem witnessStep (ok : run N (seed N) moves = some s)
    (h : Active P special N L s (.witness A t) Γ w xs pc) :
    ∃ v ys u, takeObject s Γ A xs = some (v,ys) ∧
      run N (seed N) (moves ++ [padMove N moves]) = some u ∧
      Active P special N L u t (A :: Γ.map F.lift) (w.objCons v) (moveSlots u id ys) pc := by
  have checked := h.checked
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at checked
  obtain ⟨e,read,valid⟩ := slotEvidence h.typed h.valid checked.1
  let B := close (Ref.protect (Ref.point ∘ (point s.now ∘ w.rep))) (Expr.values w.nums) A
  change Valid N _ L s (.ex B) e at valid
  cases valid with
  | @ex _ _ v _ child bound proof =>
    let ys : Slots := (B.openObj 0 (point s.now v),child) :: xs
    have opened : B.openObj 0 (point s.now v) =
        onBoard s.now (w.objCons v).rep (w.objCons v).nums A := by
      change _ = actual (point s.now ∘ (w.objCons v).rep) w.nums A
      rw [objEnv]
      exact actual_ex (point s.now ∘ w.rep) w.nums A rfl (point s.now v)
    have room := h.room
    rw [height] at room
    have pending : Pending P special N L s t (A :: Γ.map F.lift) (w.objCons v) ys pc := by
      refine ⟨checked.2,h.placed,by omega,⟨?_,?_⟩,?_,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | old
        · exact bound
        · exact h.fit.1 _ old
      · intro C mem
        simp only [Frame.objCons,List.length_cons]
        rcases List.mem_cons.mp mem with rfl | old
        · have := h.fit.2 _ checked.1
          simp only [F.obj,F.num] at this
          omega
        · obtain ⟨D,hd,rfl⟩ := List.mem_map.mp old
          have := h.fit.2 _ hd
          have shift := objShift D Nat.succ (fun _ => Nat.le_refl _)
          unfold F.lift
          omega
      · rw [show ys = _ :: xs from rfl,List.map_cons,h.typed,← types_obj s w v Γ,opened]
        rfl
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | old
        · exact proof
        · exact h.valid _ old
    obtain ⟨u,play,next⟩ := pending.step h.clear ok
    exact ⟨v,ys,u,by rw [takeObject,read]; rfl,play,next⟩

def takeNumber (_s : State) (Γ : Ctx) (A : F) (xs : Slots) : Option (Nat × Slots) := do
  let (.exN B,.number v e) ← xs[slot A.exN Γ]? | none
  return (v,(B.openNum 0 v,e) :: xs)

theorem witnessNStep (ok : run N (seed N) moves = some s)
    (h : Active P special N L s (.witnessN A t) Γ w xs pc) :
    ∃ v ys u, takeNumber s Γ A xs = some (v,ys) ∧
      run N (seed N) (moves ++ [padMove N moves]) = some u ∧
      Active P special N L u t (A :: Γ.map F.liftN) (w.numCons v) (moveSlots u id ys) pc := by
  have checked := h.checked
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at checked
  obtain ⟨e,read,valid⟩ := slotEvidence h.typed h.valid checked.1
  let B := close (Ref.point ∘ (point s.now ∘ w.rep)) (Expr.protect (Expr.values w.nums)) A
  change Valid N _ L s (.exN B) e at valid
  cases valid with
  | @exN _ _ v _ child proof =>
    let ys : Slots := (B.openNum 0 v,child) :: xs
    have opened : B.openNum 0 v =
        onBoard s.now (w.numCons v).rep (w.numCons v).nums A := by
      exact actual_exN (point s.now ∘ w.rep) w.nums A rfl v
    have room := h.room
    rw [height] at room
    have pending : Pending P special N L s t (A :: Γ.map F.liftN) (w.numCons v) ys pc := by
      refine ⟨checked.2,h.placed,by omega,⟨?_,?_⟩,?_,?_⟩
      · exact h.fit.1
      · intro C mem
        simp only [Frame.numCons,List.length_cons]
        rcases List.mem_cons.mp mem with rfl | old
        · have := h.fit.2 _ checked.1
          simp only [F.obj,F.num] at this
          omega
        · obtain ⟨D,hd,rfl⟩ := List.mem_map.mp old
          have := h.fit.2 _ hd
          have shift := numShift D nextVar (fun _ => Nat.le_refl _)
          unfold F.liftN
          omega
      · rw [show ys = _ :: xs from rfl,List.map_cons,h.typed,← types_num s w v Γ,opened]
        rfl
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | old
        · exact proof
        · exact h.valid _ old
    obtain ⟨u,play,next⟩ := pending.step h.clear ok
    exact ⟨v,ys,u,by rw [takeNumber,read]; rfl,play,next⟩

end TimeTravelZF.Aux.Replay
