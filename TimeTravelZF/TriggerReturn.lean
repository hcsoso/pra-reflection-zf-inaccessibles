import TimeTravelZF.TriggerGate

/-! The first trip for a missing member or a collection failure.
It restores v, identifies the entire parameter prefix, and leaves
enough budget for the next draw. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Trigger
open Game

variable {N v k : Nat} {s u : State} {L : Ledger} {C : ZF.Formula}
    {params : List Nat} {t : Trigger} {moves : List Move}

theorem consecutive (N v k : Nat) (r : Bool) :
    companion v (dot N v k r) (dot N (v+1) (k+1)) = true := by
  rw [companion_iff]
  refine ⟨rfl,fun i => ?_⟩
  simp only [dot,List.mem_range]
  omega

def back (v : Nat) := Move.trip (v+1) (v+2) (v+1) (v+2) (v+1)

structure Returned (N v k : Nat) (s u : State) (L : Ledger) (C : ZF.Formula)
    (params : List Nat) (t : Trigger) : Prop where
  pass : Passage s u ((v+2) + ·) (N-1)
  align : ∀ i, i ≤ v → u.now.same i (v+2+i) = true
  room : 1 < u.now.budget
  last : u.now.dots[v]? = some (dot N v k t.isCollection)
  special : specialTest N v k L C params u.now t = true

theorem Support.firstReturn (h : Support N v k s L C params t)
    (ok : run N (seed N) moves = some s) :
    ∃ u, run N (seed N) (moves ++ [back v]) = some u ∧ Returned N v k s u L C params t := by
  obtain ⟨p,hp,valid⟩ := h.page
  simp only [pageTest,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨length,room,last,pivot⟩,special⟩ := valid
  let g := dot N (v+1) (k+1)
  let m := dot N (v+2) (k+2)
  let d : Travel s N (v+1) (v+2) (v+1) (v+2) (v+1) :=
    ⟨g,m,g,m,p,g,v+1,h.key,h.mark,h.key,h.mark,consecutive N (v+1) (k+1) true,
      rfl,consecutive N (v+1) (k+1) true,hp,pivot,List.getElem?_range (Nat.lt_succ_self _),rfl⟩
  have paid := h.paid
  obtain ⟨play,matchAll⟩ := d.oneReturn (r := N-1) ok rfl (by change N-1+1 ≤ N; omega)
  have shift : d.shift = ((v+2) + ·) := by
    funext i
    change p.dots.length+i = _
    rw [length]
  refine ⟨d.out,play,?_,?_,room,d.past_lookup last,?_⟩
  · rw [← shift]
    exact Passage.of_trip d ok
  · intro i hi
    rw [← show d.shift i = v+2+i by rw [shift]]
    have bound := (List.getElem?_eq_some_iff.mp h.key).choose
    exact matchAll (w := i) (List.mem_range.mpr (Nat.lt_succ_of_le hi))
      (List.getElem?_range (by omega)) ((saturated_run ok).refl (by omega))
  · cases t with
    | left | right => exact special
    | collectAt a =>
      simp only [specialTest,decide_eq_true_eq] at special ⊢
      obtain ⟨hv,hk,ha,scopeOK,early,roof,lt,edge⟩ := special
      exact ⟨hv,hk,ha,scopeOK,early,d.past_lookup roof,lt,
        (Graded.restored d (recorded_run ok) 0).below
          (by change params.getD a 0 < p.dots.length; omega)
          (by change v-1 < p.dots.length; omega) edge⟩

end TimeTravelZF.Aux.Replay.Trigger
