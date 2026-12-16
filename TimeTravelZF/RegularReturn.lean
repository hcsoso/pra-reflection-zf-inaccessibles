import TimeTravelZF.RegularOffer

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Reg
open Game

variable {N a x : Nat} {s : State} {L : Ledger} {test next : EntryTest} {e : Evidence}
    {w : Frame} {P : List Site} {moves : List Move} {c : Resumption}

theorem readGate {deps : Slots} (kind : w.kind = .regularity)
    (h : check P N next s L w (deps.map Prod.fst) = true) :
    ∃ a x d m, w.reps = [a,x] ∧ w.hole = rawOverlap 0 1 ∧ w.nums = [] ∧
      a < s.now.dots.length ∧ x < s.now.dots.length ∧
      1 < N ∧ s.now.budget = N-1 ∧ s.now.pointer = some x ∧ deps = stash s a x d m := by
  simp only [check,entry,tableTest,Trigger.gate,gate,kind,reduceCtorEq,ite_false,ite_true] at h
  split at h
  · rename_i a x reps
    obtain ⟨hole,nums,ha,hx,large,budget,pin,typed⟩ := of_decide_eq_true h
    match deps with
    | [(A,d),(B,m)] =>
      simp only [List.map_cons,List.map_nil,List.cons.injEq] at typed
      exact ⟨a,x,d,m,reps,hole,nums,ha,hx,large,budget,pin,by rw [typed.1,typed.2.1]; rfl⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp at typed
  · contradiction

theorem restored (h : Delivered N (check P N next) L moves c) (kind : c.frame.kind = .regularity) :
    ∃ a x d m e, c.frame.reps = [a,x] ∧
      c.inputs = (overlap (pt c.out a) (pt c.out x),e) :: stash c.out a x d m ∧
      0 < c.out.now.budget ∧ c.out.now.pointer = some x ∧
      Candidate N (check P N next) L c.out a x d m ∧
      Valid N (check P N next) L c.out (overlap (pt c.out a) (pt c.out x)) e := by
  obtain ⟨b,K,deps,e,_,gateOK,ct,ptr,maps,inputs⟩ := h.origin
  obtain ⟨a,x,d,m,reps,hole,nums,ha,hx,large,budget,pin,rfl⟩ := readGate kind gateOK
  have body : c.frame.expected c.out id = overlap (pt c.out a) (pt c.out x) := by
    unfold Frame.expected Frame.rep
    rw [reps,hole,nums]
    rfl
  rw [body,stash_image (maps 0) (frozenSat b) (saturated_run h.legal) ha hx] at inputs
  have good := h.inputs
  rw [inputs] at good
  refine ⟨a,x,d.send id,m.send id,e,reps,inputs,by omega,ptr.trans pin,
    ⟨(maps 0).toGraded.valid ha,(maps 0).toGraded.valid hx,?_,?_⟩,good _ (List.mem_cons_self ..)⟩
  · exact good _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact good _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem lower {d m : Evidence} (h : Candidate N test L s a x d m)
    (sat : s.now.Saturated) (pin : s.now.pointer = some x)
    (challenge : Valid N test L s (overlap (pt s a) (pt s x)) e) :
    ∃ y l r, e = .witness y (.pair l r) ∧ Candidate N test L s a y d l ∧
      Regularity.Allowed s.now y := by
  cases challenge with
  | @ex _ _ y _ _ hy val =>
    obtain ⟨l,r,rfl,left,right⟩ := Trigger.takePair val
    refine ⟨y,l,r,rfl,⟨h.domain,hy,h.deny,left⟩,?_⟩
    rw [Regularity.Allowed,pin]
    exact Trigger.pathAt sat hy h.member (right.edge sat)

end TimeTravelZF.Aux.Replay.Reg
