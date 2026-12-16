import TimeTravelZF.CollectionInput

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Trigger
open Game GraphFacts

variable {N q k x y a : Nat} {s u : State} {L : Ledger} {C : ZF.Formula}
    {params : List Nat} {check : EntryTest} {m arg no : Evidence}

theorem pair_valid {D : F} (width : D.obj ≤ params.length+2)
    (hx : x < s.now.dots.length) (hy : y < s.now.dots.length)
    (bound : ∀ i, i < params.length → coords params i < s.now.dots.length) :
    ∀ i, i < D.obj → pairEnv x y (coords params) i < s.now.dots.length := by
  intro i hi
  match i with
  | 0 => exact hx
  | 1 => exact hy
  | j+2 => exact bound j (by omega)

structure ReadyCollect (N : Nat) (check : EntryTest) (L : Ledger) (s : State)
    (x y q k : Nat) (params : List Nat) (C : ZF.Formula) (arg no : Evidence) : Prop where
  pos : 0 < q
  tick : 0 < k
  pivot : s.now.dots[q-1]? = some (dot N (q-1) (k-1))
  upper : s.now.dots[q]? = some (dot N q k)
  member : x < s.now.dots.length
  witness : y < s.now.dots.length
  edge : s.now.below x (q-1) = true
  early : ∀ i, i < params.length → coords params i < q-1
  scopeOK : C.Scoped (params.length+2)
  paid : sourceGrade (F.embed C) + 3 ≤ N
  yes : Valid N check L s (onBoard s.now (pairEnv x y (coords params)) [] (F.embed C)) arg
  denied : Valid N check L s (.neg (onBoard s.now (pairEnv x q (coords params)) [] (target C))) no

theorem prepareCollect (h : Support N q k s L C params (.collectAt a))
    (ret : Returned N q k s u L C params (.collectAt a)) (sa : s.now.Saturated) (sb : u.now.Saturated)
    (hx : x < s.now.dots.length) (hy : y < s.now.dots.length)
    (mem : Valid N check L s (.mem (pt s x) (pt s (coords params a))) m)
    (yes : Valid N check L s (onBoard s.now (pairEnv x y (coords params)) [] (F.embed C)) arg)
    (denied : Valid N check L s (.neg (onBoard s.now (pairEnv x q (coords params)) [] (target C))) no) :
    ReadyCollect N check L u (q+2+x) (q+2+y) q k params C
      (arg.send ((q+2) + ·)) (no.send ((q+2) + ·)) := by
  have test := ret.special
  simp only [specialTest,decide_eq_true_eq,List.all_eq_true] at test
  obtain ⟨pos,tick,ha,scopeOK,allEarly,pivot,_,edge⟩ := test
  have early : ∀ i, i < params.length → coords params i < q-1 := by
    intro i hi
    rw [coords,List.getD,List.getElem?_eq_getElem hi]
    exact allEarly _ (List.getElem_mem hi)
  have bound := fun i hi => Nat.lt_trans (h.coord (i := i) hi) h.valid
  have mapp := ret.pass
  have mx := mapp.toGraded.valid hx
  have my := mapp.toGraded.valid hy
  have paid := h.paid
  have size := (F.embed_fits scopeOK 0).1
  have limit := target_width scopeOK
  refine ⟨pos,tick,pivot,ret.last,mx,my,?_,early,scopeOK,paid,?_,?_⟩
  · have path := mapp.below hx (bound a ha) (pathAt sa hx (bound a ha) (mem.edge sa))
    have same := ret.align _ (Nat.le_of_lt (h.coord ha))
    have valid := (List.getElem?_eq_some_iff.mp pivot).choose
    obtain ⟨_,_,g⟩ := sb
    simp only [Board.same,Board.below,g,List.contains_iff_mem] at path edge same ⊢
    exact down_trans path (same_down_same (same_symm same) edge (same_refl valid))
  · have value := yes.transport mapp sa sb (Extends.refl _) (by
      unfold onBoard actual; rw [grade_close]; omega)
    rw [send_onBoard mapp.toGraded sa sb _ _ _ (pair_valid size hx hy bound)] at value
    rw [onBoard_congr sb _ _ (((q+2) + ·) ∘ pairEnv x y (coords params)) [] ?_]
    · exact value
    · intro i hi
      match i with
      | 0 => exact sb.refl mx
      | 1 => exact sb.refl my
      | j+2 => exact ret.align _ (Nat.le_of_lt (h.coord (i := j) (by omega)))
  · have value := denied.transport mapp sa sb (Extends.refl _) (by
      unfold onBoard actual; rw [Body.grade,grade_close,target_grade]; omega)
    rw [Body.send,send_onBoard mapp.toGraded sa sb _ _ _ (pair_valid limit hx h.valid bound)] at value
    rw [onBoard_congr sb _ _ (((q+2) + ·) ∘ pairEnv x q (coords params)) [] ?_]
    · exact value
    · intro i hi
      match i with
      | 0 => exact sb.refl mx
      | 1 => exact ret.align q (Nat.le_refl _)
      | j+2 => exact ret.align _ (Nat.le_of_lt (h.coord (i := j) (by omega)))

end TimeTravelZF.Aux.Replay.Trigger
