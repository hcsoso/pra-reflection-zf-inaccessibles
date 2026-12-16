import TimeTravelZF.TriggerReturn

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Trigger
open Game

variable {N v k a x : Nat} {s u : State} {L : Ledger} {C : ZF.Formula}
    {params : List Nat} {t : Trigger}

theorem born (s : State) (N : Nat) (b : Option Nat) :
    (s.birth N b).now.dots[s.now.dots.length]? =
      some (dot N s.now.dots.length s.archive.length b.isNone) := by
  simp [State.birth,dot]

theorem old {i : Nat} {d : Dot} (h : s.now.dots[i]? = some d) (N : Nat) (b : Option Nat) :
    (s.birth N b).now.dots[i]? = some d := by
  simp only [State.birth,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]

theorem fromTail (len : s.now.dots.length = v+1) (tick : s.archive.length = k+1)
    (paid : sourceGrade (F.embed C) + 3 ≤ N) (early : ∀ i ∈ params, i < v)
    (last : s.now.dots[v]? = some (dot N v k t.isCollection)) (room : 1 < s.now.budget)
    (special : specialTest N v k L C params (s.birth N none).now t = true) :
    Support N v k (roofs N 2 s) L C params t := by
  let p := s.birth N none
  have len' : p.now.dots.length = v+2 := by simp [p,State.birth,len]
  have tick' : p.archive.length = k+2 := by simp [p,State.birth,tick]
  have g := born s N none
  rw [len,tick] at g
  have m := born p N none
  rw [len',tick'] at m
  refine ⟨paid,early,old (old last N none) N none,old g N none,m,p.now,?_,?_⟩
  · change (p.archive ++ [p.now])[k+2]? = some p.now
    rw [← tick']
    simp
  · rw [pageTest,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨len',room,old last N none,g⟩,special⟩

theorem four (s : State) (N : Nat) (lt : a < params.length)
    (bound : ∀ i ∈ params, i < s.now.dots.length)
    (paid : sourceGrade (F.embed C) + 3 ≤ N) (scopeOK : C.Scoped (params.length+2))
    (room : 1 < s.now.budget) :
    Support N (s.now.dots.length+1) (s.archive.length+1) (roofs N 4 s) L C params (.collectAt a) := by
  let p := s.birth N none
  let q := p.birth N none
  have len : p.now.dots.length = s.now.dots.length+1 := by simp [p,State.birth]
  have tick : p.archive.length = s.archive.length+1 := by simp [p,State.birth]
  have last := born p N none
  rw [len,tick] at last
  apply fromTail (s := q) (by simp [q,State.birth,len]) (by simp [q,State.birth,tick])
    paid (fun i hi => Nat.lt_succ_of_lt (bound i hi)) last room
  simp only [specialTest,decide_eq_true_eq,Nat.add_sub_cancel]
  have ha : params.getD a 0 < s.now.dots.length := by
    rw [List.getD,List.getElem?_eq_getElem lt]
    exact bound _ (List.getElem_mem lt)
  refine ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _,lt,scopeOK,by simpa [List.all_eq_true] using bound,
    old (old (born s N none) N none) N none,ha,?_⟩
  have pass := roof_pass N 2 p 0
  exact pass.below (by rw [len]; exact Nat.lt_succ_of_lt ha) (by rw [len]; omega) (under_roof N ha)

theorem collectionDraw (drawn : draw N s x 4 = some u) (lt : a < params.length)
    (bound : ∀ i ∈ params, i < s.now.dots.length)
    (paid : sourceGrade (F.embed C) + 3 ≤ N) (scopeOK : C.Scoped (params.length+2))
    (room : 1 < u.now.budget) :
    Support N (s.now.dots.length+5) (s.archive.length+5) u L C params (.collectAt a) := by
  rw [draw_result drawn] at room ⊢
  let b := paidBoard N s x
  have h := insert_size N 4 x b
  have early : ∀ i ∈ params, i < (inserts N 4 x b).now.dots.length := by
    rw [h.1]
    exact fun i hi => Nat.lt_of_lt_of_le (bound i hi) (Nat.le_add_right _ _)
  have cert := four (L := L) (inserts N 4 x b) N lt early paid scopeOK room
  rw [h.1,h.2] at cert
  exact cert

end TimeTravelZF.Aux.Replay.Trigger
