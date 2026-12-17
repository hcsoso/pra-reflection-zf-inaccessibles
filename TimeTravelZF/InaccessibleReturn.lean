import TimeTravelZF.InaccessibleMarks
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open GraphFacts
variable {p b : Board} {key marker pivot : Dot} {n j z i : Nat}

variable {N x u : Nat} {s t : State}

theorem Ready.batchOK (h : Ready n N s) {c : Bool} {as : List Birth}
    (prev : c = true → LastFull n N s.now) (ok : births n N s c as = some t) :
    Ready n N t := by
  induction as generalizing s c with
  | nil => cases ok; exact h
  | cons a as ih =>
    obtain ⟨v,hv,ht⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r,last⟩ := h.birthOK prev hv
    exact ih r (fun _ => last) ht

theorem Marked.controls {pages : List Board} (h : Marked n N pages b)
    (count : Nat) (ptr : Option Nat) :
    Marked n N pages {b with counter := count, pointer := ptr} := by
  intro x z edge
  exact ⟨(h edge).valid⟩

theorem Ready.stepOK (h : Ready n N s) {a : Move} (ok : step n N s a = some t) :
    Ready n N t := by
  have safe := h.safe.stepOK ok
  cases a with
  | travel =>
    simp only [step,travel,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨_,_,_,_,_,_,_,_,p,hp,_,_,_,_,_,_,rfl⟩ := ok
    exact ⟨safe,closeDiagonal _ _ _ _,(h.saved p (List.mem_of_getElem? hp)).pasteOK h.marked,h.saved⟩
  | descend =>
    simp only [step,descend,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact ⟨safe,h.diagonal,h.marked.controls _ _,h.saved⟩
  | draw =>
    simp only [step,draw,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rest⟩ := ok
    apply Ready.batchOK _ (by simp) rest
    exact ⟨⟨h.safe.current,h.safe.past,h.safe.ordered,h.safe.smaller⟩,h.diagonal,h.marked.controls _ _,h.saved⟩

theorem Ready.runOK (h : Ready n N s) {as : List Move} (ok : run n N s as = some t) :
    Ready n N t := by
  induction as generalizing s with
  | nil => cases ok; exact h
  | cons a as ih =>
    obtain ⟨v,hv,ht⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (h.stepOK hv) ht

theorem ready {as : List Move} (ok : run n N (seed n N) as = some t) :
    Ready n N t := by
  apply Ready.runOK _ ok
  exact ⟨reachable (as := []) rfl,closeDiagonal _ _ _ _,by simp [Marked,seed,Board.close],
    by simp [seed]⟩

/-- The right copy keeps at least the requested credit up to the old credit. -/
theorem keepCredit {a : Dot} (credit : u+1 ≤ key.credit) (ha : b.ordinary n i = some a) :
    ∃ d, (paste n p b key marker pivot j z).ordinary n (right n p.dots.length i) = some d ∧
      min a.credit u ≤ d.credit ∧ d.tick = a.tick := by
  refine ⟨_,future_slot ha,?_,rfl⟩
  simp only [Dot.carry]
  omega

/-- Lemma 2.1. The marked second individual itself serves as the marker.
The first can even be an insert. The conclusion names the actual trip,
the preserved controls, all the credit bounds and the parameter matches. -/
theorem returnPair {as : List Move} (ok : run n N (seed n N) as = some s)
    (edge : (x,z) ∈ s.now.marks) (hx : s.now.ordinary n x = some key)
    (credit : u+1 ≤ key.credit) :
    ∃ m p j t, s.now.ordinary n z = some m ∧ s.pages[m.tick]? = some p ∧
      step n N s (.travel x z z j) = some t ∧ t.pages = s.pages ∧
      t.now.counter = p.counter ∧ t.now.pointer = p.pointer ∧
      (∀ i a, s.now.ordinary n i = some a →
        ∃ d, t.now.ordinary n (right n p.dots.length i) = some d ∧
          min a.credit u ≤ d.credit ∧ d.tick = a.tick) ∧
      (∀ i < j, ∃ y, key.hist[i]? = some y ∧ t.now.same i (right n p.dots.length y) = true) := by
  have h := ready ok
  obtain ⟨k,m,p,j,v,hk,hm,roof,hp,hv,c,tick,atx,hist⟩ := (h.marked edge).valid
  rw [hx] at hk
  cases hk
  have diag := h.diagonal x (slot_bound hx).2
  have pos : 0 < key.credit := by omega
  refine ⟨m,p,j,⟨s.pages,paste n p s.now key m v j z⟩,hm,hp,?_,rfl,rfl,rfl,
    fun _ _ ha => keepCredit credit ha,?_⟩
  · simp [step,travel,guard,edge,hx,hm,roof,hp,hv,atx,pos,c,diag,tick]
  · have bound := slot_bound hv
    have full := ((h.safe.past p (List.mem_of_getElem? hp)) (ordinary_lookup hv)).2 c
    have len : v.hist = List.range j := by rw [full.1,Nat.add_sub_of_le bound.1]
    intro i hi
    obtain ⟨y,hy,ey⟩ := hist i hi
    refine ⟨y,ey,parameters (Nat.lt_trans hi bound.2) hy ?_ ey⟩
    rw [len]
    exact List.getElem?_range hi

end TimeTravelZF.Inaccessible
