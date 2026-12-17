import TimeTravelZF.InaccessibleReturn
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open GraphFacts
variable {p b : Board} {key marker pivot : Dot} {n j z i : Nat}

variable {N : Nat} {s t : State}

theorem Safe.before (h : Safe n N s) (hi : s.pages[i]? = some p)
    (hj : s.pages[j]? = some b) (lt : i < j) : p.dots.length < b.dots.length := by
  obtain ⟨li,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨lj,rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact List.pairwise_iff_getElem.mp h.ordered i j li lj lt

/-- Birth numbers may skip integers on a trip but cannot be reused. -/
theorem Safe.birthNumber (h : Safe n N s) (hi : s.pages[i]? = some p)
    (hj : s.pages[j]? = some b) : p.dots.length = b.dots.length ↔ i = j := by
  constructor
  · intro same
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact False.elim (Nat.ne_of_lt (h.before hi hj lt) same)
    · exact eq
    · exact False.elim (Nat.ne_of_lt (h.before hj hi gt) same.symm)
  · rintro rfl
    rw [hi] at hj
    cases hj
    rfl

theorem birth_size {c : Bool} {a : Birth} (ok : birth n N s c a = some t) :
    t.now.dots.length = s.now.dots.length+1 ∧ t.pages = s.pages ++ [s.now] := by
  simp only [birth,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨⟨_,_,_⟩,_,rfl⟩ := ok
  simp [Board.close]

theorem batch_size {c : Bool} {as : List Birth} (ok : births n N s c as = some t) :
    t.now.dots.length = s.now.dots.length+as.length ∧
    t.pages.length = s.pages.length+as.length := by
  induction as generalizing s c with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons a as ih =>
    obtain ⟨v,hv,ht⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨d,p⟩ := birth_size hv
    obtain ⟨e,q⟩ := ih ht
    rw [p,List.length_append,List.length_singleton] at q
    rw [List.length_cons]
    omega

theorem draw_size {as : List Birth} (ok : draw n N s as = some t) :
    s.now.dots.length < t.now.dots.length ∧ t.pages.length = s.pages.length+as.length := by
  simp only [draw,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,paid,rest⟩ := ok
  obtain ⟨d,p⟩ := batch_size rest
  refine ⟨?_,p⟩
  rw [d]
  cases as with
  | nil => simp [guard] at paid
  | cons => exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

end TimeTravelZF.Inaccessible
