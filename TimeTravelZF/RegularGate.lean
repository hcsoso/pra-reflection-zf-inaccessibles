import TimeTravelZF.CollectionResponse

/-! Ordinary proof control starts clear. Only the regularity entry
expects the pointer to name a particular saved individual. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Reg
open Game

def overlap (a x : Ref) : Body := .ex (.conj (.mem (.bound 0) a) (.mem (.bound 0) x))
def goal (a : Ref) : Body := .ex (.conj (.mem (.bound 0) a) (.neg (overlap a (.bound 1))))

def frame (a x : Nat) : Frame := ⟨.regularity,0,[],rawOverlap 0 1,[a,x],[]⟩

def stash (s : State) (a x : Nat) (d m : Evidence) : Slots :=
  [(.neg (goal (pt s a)),d),(.mem (pt s x) (pt s a),m)]

def gate (N : Nat) (next : EntryTest) : EntryTest := fun s L w ctx =>
  if w.kind = .regularity then
    match w.reps with
    | [a,x] => decide (w.hole = rawOverlap 0 1 ∧ w.nums = [] ∧
        a < s.now.dots.length ∧ x < s.now.dots.length ∧
        1 < N ∧ s.now.budget = N-1 ∧ s.now.pointer = some x ∧
        ctx = [.neg (goal (pt s a)),.mem (pt s x) (pt s a)])
    | _ => false
  else next s L w ctx

abbrev check (P : List Site) (N : Nat) (next : EntryTest) :=
  entry P (Trigger.gate N (gate N next))

variable {P : List Site} {N x a : Nat} {s u : State} {L : Ledger}
  {next test : EntryTest} {d m : Evidence} {moves : List Move}

structure Candidate (N : Nat) (test : EntryTest) (L : Ledger) (s : State)
    (a x : Nat) (d m : Evidence) : Prop where
  domain : a < s.now.dots.length
  member : x < s.now.dots.length
  deny : Valid N test L s (.neg (goal (pt s a))) d
  value : Valid N test L s (.mem (pt s x) (pt s a)) m

theorem send_goal {r : Nat} (pass : Passage s u id r) (sa : s.now.Saturated)
    (sb : u.now.Saturated) (ha : a < s.now.dots.length) :
    (goal (pt s a)).send (point u.now ∘ id) = goal (pt u a) := by
  simp only [goal,overlap,Body.send,send_pt pass sa sb ha]
  rfl

theorem Candidate.carry (h : Candidate N test L s a x d m)
    (pass : ∀ r, Passage s u id r) (sa : s.now.Saturated) (sb : u.now.Saturated) :
    Candidate N test L u a x (d.send id) (m.send id) := by
  have deny := h.deny.transport (pass _) sa sb (Extends.refl _) (Nat.le_refl _)
  have val := h.value.transport (pass _) sa sb (Extends.refl _) (Nat.le_refl _)
  rw [Body.send,send_goal (pass 0) sa sb h.domain] at deny
  rw [Body.send,send_pt (pass 0) sa sb h.member,send_pt (pass 0) sa sb h.domain] at val
  exact ⟨(pass 0).toGraded.valid h.domain,(pass 0).toGraded.valid h.member,deny,val⟩

theorem Candidate.save (h : Candidate N test L s a x d m) :
    Holds N test L s (stash s a x d m) := by
  intro p hp
  simp only [stash,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact h.deny
  · exact h.value

theorem stash_image {r : Nat} (pass : Passage s u id r) (sa : s.now.Saturated)
    (sb : u.now.Saturated) (ha : a < s.now.dots.length) (hx : x < s.now.dots.length) :
    moveSlots u id (stash s a x d m) = stash u a x (d.send id) (m.send id) := by
  simp only [moveSlots,stash,List.map_cons,List.map_nil]
  simp only [Body.send,send_goal pass sa sb ha,send_pt pass sa sb hx,send_pt pass sa sb ha,id_eq]

theorem Candidate.accept (h : Candidate N (check P N next) L s a x d m)
    (ok : run N (seed N) moves = some s) (large : 1 < N)
    (budget : s.now.budget = N) (pin : s.now.pointer = some x) (base : Nat) :
    check P N next (page N s base) L (frame a x)
      ((moveSlots (page N s base) id (stash s a x d m)).map Prod.fst) = true := by
  have sat : (page N s base).now.Saturated := by
    simp only [page,Minimum.roofs_succ,Board.Saturated,State.birth,List.length_append,
      List.length_cons,List.length_nil]
    exact ⟨_,_,rfl⟩
  have pass := page_pass N s base 0
  rw [stash_image pass (saturated_run ok) sat h.domain h.member]
  have controls := page_controls (s := s) (by omega) N base
  simp only [check,entry,tableTest,frame,Trigger.gate,gate,reduceCtorEq,ite_false,ite_true,
    decide_eq_true_eq]
  exact ⟨True.intro,True.intro,pass.toGraded.valid h.domain,pass.toGraded.valid h.member,large,
    controls.1.trans (by rw [budget]),controls.2.trans pin,rfl⟩

end TimeTravelZF.Aux.Replay.Reg
