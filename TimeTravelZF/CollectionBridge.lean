import TimeTravelZF.CollectionFirst

/-! The second trip identifies the argument and all parameters. Neither
the witness nor the collecting roof is required to match its other copy. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Trigger
open Game

def cross (s : State) (q : Nat) :=
  Move.trip (q-1) q (s.now.dots.length+2) (s.now.dots.length+3) (q-1)

def offset (s : State) (i : Nat) := s.now.dots.length+3+i

structure Crossed (N : Nat) (s o : State) (x y q : Nat) : Prop where
  past : ∀ r, Passage s o id r
  future : Passage s o (offset s) (N-1)
  below : o.now.below y (offset s q) = true
  member : o.now.same x (offset s x) = true
  params : ∀ i, i < q-1 → o.now.same i (offset s i) = true

variable {N q k x y base : Nat} {s u : State} {L : Ledger} {C : ZF.Formula}
    {params : List Nat} {check : EntryTest} {arg no : Evidence} {moves : List Move}

theorem ReadyCollect.crossing (h : ReadyCollect N check L s x y q k params C arg no)
    (ok : run N (seed N) moves = some s) (drawn : draw N s base 2 = some u) :
    ∃ o, run N (seed N) ((moves ++ [.draw base 2]) ++ [cross s q]) = some o ∧
      Crossed N s o x y q := by
  let b : Batch N := ⟨moves,s,u,base,0,0,ok,drawn,Nat.le_refl _⟩
  have first : b.first = s.now.dots.length+2 := by
    change Minimum.slot (Minimum.start N s base 0) 0 = _
    rw [Minimum.start_slot]
  have play := drawPlay ok drawn
  have sat := saturated_run play
  have live := Passage.of_draw drawn N
  have frozen (r : Nat) : Passage s b.frozen id r := page_pass N s base r
  have cap : Caps N (paidBoard N s base) := caps_run (u := s) ok
  have past : Capped N b.frozen.now := ((cap.inserts 2 base).roofs 1).1
  have pivot := exact_copy (frozen N) past h.pivot rfl
  have hk := exact_copy live (caps_run play).1 h.pivot rfl
  have hz := exact_copy live (caps_run play).1 h.upper rfl
  have hp := (List.getElem?_eq_some_iff.mp h.pivot).choose
  have hq := (List.getElem?_eq_some_iff.mp h.upper).choose
  have hx := h.member
  have pairOK := consecutive N (q-1) (k-1) true
  rw [Nat.sub_add_cancel h.pos,Nat.sub_add_cancel h.tick] at pairOK
  obtain ⟨pair,_⟩ := b.fresh
  let t := pair.travel
  have coord (i : Nat) (hi : i < s.now.dots.length) : t.mark.hist[i]? = some i := by
    rw [show t.mark.hist = (List.range (b.first+1)).map id from pair.mark,List.map_id,first]
    exact List.getElem?_range (by omega)
  let d : Travel u N (q-1) q b.first (b.first+1) (q-1) :=
    ⟨_,_,t.first,t.mark,b.frozen.now,_,q-1,hk,hz,t.firstAt,t.markAt,pairOK,t.roof,t.markPair,
      t.page.trans (congrArg some pair.page),pivot,coord _ hp,rfl⟩
  have paid := h.paid
  obtain ⟨legal,edge,matched,parameters,_⟩ := d.collect (r := sourceGrade (F.embed C)) play rfl
    (by change sourceGrade (F.embed C)+2 ≤ N; omega)
    ((frozen N).toGraded.valid h.witness) (sat.refl (live.toGraded.valid hq))
    ((frozen N).below hx hp h.edge) (coord x hx) (sat.refl (live.toGraded.valid hx))
  have shift : d.shift = offset s := by
    have len : b.frozen.now.dots.length = s.now.dots.length+3 := by
      rw [Batch.frozen,Minimum.roofs_width]
      change b.first+1 = _
      rw [first]
    funext i
    change b.frozen.now.dots.length+i = _
    rw [len]
    rfl
  refine ⟨d.out,?_,?_,?_,?_,?_,?_⟩
  · unfold cross
    rw [← first,show s.now.dots.length+3 = b.first+1 by rw [first]]
    exact legal
  · intro r
    have restore : Passage b.frozen d.out id r :=
      ⟨Graded.restored d (recorded_run play) r,fun h => pair.archive h⟩
    have both := (frozen r).comp restore
    rw [Nat.min_self] at both
    exact both
  · rw [← shift]
    have future : Passage u d.out d.shift (N-1) := Passage.of_trip d play
    have both := (Passage.of_draw drawn (N-1)).comp future
    rw [Nat.min_self] at both
    exact both
  · rw [← shift]; exact edge
  · rw [← shift]; exact matched
  · intro i hi
    have atKey : d.key.hist[i]? = some i := List.getElem?_range hi
    obtain ⟨j,atPivot,eq⟩ := parameters atKey (sat.refl (live.toGraded.valid (Nat.lt_trans hi hp)))
    have same : d.pivot.hist[i]? = some i := List.getElem?_range hi
    cases Option.some.inj (atPivot.symm.trans same)
    rw [← shift]
    exact eq

end TimeTravelZF.Aux.Replay.Trigger
