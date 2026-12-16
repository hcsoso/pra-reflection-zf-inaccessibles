import TimeTravelZF.ReplayCall

/-! The first insertion failure. An independent key opens the saved
membership evidence. The next move calls the denial on the exposed value. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

variable {N : Nat} {check : EntryTest} {L K : Ledger} {s : State}
    {moves : List Move} {f : Nat → Nat} {b : Batch N} {a j v t x z : Nat}
    {pay upper : Dot} {ρ : Nat → Nat} {coords : List Nat} {C : ZF.Formula}
    {yes no : Evidence}

def openCall (N : Nat) (s : State) (x z : Nat) (record denial : Evidence) :
    Option (Move × Resumption) := do
  let .seal y t _ j payload := record | none
  let marker ← s.now.dots[t]?
  let action := Move.trip x z y t j
  let out ← step N s action
  let result ← call N out (denial.send (marker.hist.length + ·)) (payload.send id)
  return (action,result)

theorem openCall_correct (p : b.Seal s f a j v t)
    (ok : run N (seed N) moves = some s)
    (inc : Extends K L) (data : Payload p K C coords ρ)
    (stored : Valid N check K b.frozen (onBoard b.frozen.now (ZF.push a ρ) [] (F.embed C)) yes)
    (hk : s.now.dots[x]? = some pay) (hz : s.now.dots[z]? = some upper)
    (pair : companion x pay upper = true) (hit : s.now.same t x = true)
    (paid : sourceGrade (F.embed C) + 2 ≤ pay.credit)
    (σ : Nat → Nat) (live : ∀ i, i+1 < (F.embed C).obj →
      ∃ w, pay.hist[coords.getD i 0]? = some w ∧ s.now.same w (σ i) = true)
    (denied : Valid N check L s (.neg (onBoard s.now (ZF.push v σ) [] (F.embed C))) no) :
    ∃ m c, openCall N s x z (.seal (f b.first) (f (b.first+1)) a j yes) no = some (m,c) ∧
      Delivered N check L (moves ++ [m]) c := by
  obtain ⟨d,play,past,future,aligned⟩ := sealedInstance p ok hk hz pair hit paid
    (F.embed C) (fun i => coords.getD i 0) ρ σ [] data.atBirth live
  have sa := saturated_run ok
  have sb := saturated_run play
  have old := stored.transport (past (sourceGrade (F.embed C))) (frozenSat b) sb inc
    (by unfold onBoard actual; rw [grade_close]; exact Nat.le_refl _)
  rw [send_onBoard (past (sourceGrade (F.embed C))).toGraded (frozenSat b) sb _ _ _ data.valid] at old
  have bounded : ∀ i, i < (F.embed C).obj → ZF.push v σ i < s.now.dots.length := by
    intro i hi
    have right {k l : Nat} (h : s.now.same k l = true) : l < s.now.dots.length := by
      obtain ⟨_,_,eq⟩ := sa
      rw [Board.same,eq,List.contains_iff_mem] at h
      exact (GraphFacts.same_bounds h).2
    cases i with
    | zero => exact right p.member
    | succ i =>
      obtain ⟨_,_,eq⟩ := live i hi
      exact right eq
  have incoming := denied.transport future sa sb (Extends.refl L)
    (by unfold onBoard actual; rw [Body.grade,grade_close]; exact Nat.le_refl _)
  rw [Body.send,send_onBoard future.toGraded sa sb _ _ _ bounded,← aligned] at incoming
  obtain ⟨c,hcall,delivered⟩ := call_correct play incoming old
  let m := Move.trip x z (f b.first) (f (b.first+1)) j
  have exec : step N s m = some d.out := by
    rw [run_append,ok] at play
    change ((step N s m).bind fun next => some next) = some d.out at play
    cases h : step N s m <;> rw [h] at play <;> exact play
  have mark : s.now.dots[f (b.first+1)]? = some d.mark := d.markAt
  have width : d.mark.hist.length = d.past.dots.length := by
    have image := (recorded_run ok).now.image (List.mem_of_getElem? d.markAt) d.page
    obtain ⟨_,_,hh⟩ := image
    rw [hh,List.length_map,List.length_range]
  refine ⟨m,c,?_,delivered⟩
  have shift : (fun i => d.mark.hist.length + i) = d.shift := by rw [width]; rfl
  unfold m at exec
  simp only [openCall,mark,bind,Option.bind,exec,shift,hcall]
  rfl

end TimeTravelZF.Aux.Replay
