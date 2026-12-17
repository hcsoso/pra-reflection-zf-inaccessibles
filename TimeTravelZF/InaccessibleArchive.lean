import TimeTravelZF.InaccessibleTravel
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open GraphFacts
variable {p b : Board} {key marker pivot : Dot} {n j z i : Nat}

variable {N : Nat} {s t : State} {pages : List Board} {d : Dot}

def Good (n N : Nat) (pages : List Board) (b : Board) : Prop :=
  ∀ ⦃i d⦄, b.dots[i]? = some d → d.credit ≤ N ∧
    (d.credit = N → d.hist = List.range (n+i) ∧
      ∃ p, pages[d.tick]? = some p ∧ p.dots.length = i)

structure Safe (n N : Nat) (s : State) : Prop where
  current : Good n N s.pages s.now
  past : ∀ p ∈ s.pages, Good n N s.pages p
  ordered : s.pages.Pairwise (fun a b => a.dots.length < b.dots.length)
  smaller : ∀ p ∈ s.pages, p.dots.length < s.now.dots.length

theorem Good.extend (h : Good n N pages b) (q : Board) : Good n N (pages ++ [q]) b := by
  intro i d hd
  obtain ⟨le,full⟩ := h hd
  refine ⟨le,fun eq => ?_⟩
  obtain ⟨hist,p,hp,len⟩ := full eq
  exact ⟨hist,p,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).choose,hp],len⟩

theorem Good.fresh (h : Good n N pages b) (l : Nat) (r : Bool) (q : Board)
    (eq : q.dots = b.dots ++ [⟨l,r,pages.length,N,List.range (b.width n)⟩]) :
    Good n N (pages ++ [b]) q := by
  intro i d hd
  rw [eq] at hd
  by_cases lt : i < b.dots.length
  · rw [List.getElem?_append_left lt] at hd
    exact h.extend b hd
  have bound := (List.getElem?_eq_some_iff.mp hd).choose
  simp only [List.length_append,List.length_cons,List.length_nil] at bound
  have ei : i = b.dots.length := by omega
  subst i
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at hd
  cases hd
  exact ⟨Nat.le_refl _,fun _ => ⟨rfl,b,by simp,rfl⟩⟩

theorem Safe.birthOK (h : Safe n N s) {c : Bool} {a : Birth}
    (ok : birth n N s c a = some t) : Safe n N t := by
  simp only [birth,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨⟨l,r,edges⟩,_,rfl⟩ := ok
  refine ⟨h.current.fresh l r _ rfl,?_,?_,?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with old | last
    · exact (h.past p old).extend _
    · obtain rfl := List.mem_singleton.mp last
      exact h.current.extend _
  · exact List.pairwise_append.mpr ⟨h.ordered,by simp,by
      intro p hp q hq
      obtain rfl := List.mem_singleton.mp hq
      exact h.smaller p hp⟩
  · intro p hp
    simp only [Board.close,List.length_append,List.length_cons,List.length_nil]
    rcases List.mem_append.mp hp with old | last
    · exact Nat.lt_succ_of_lt (h.smaller p old)
    · obtain rfl := List.mem_singleton.mp last
      exact Nat.lt_succ_self _

theorem Safe.batchOK (h : Safe n N s) {c : Bool} {as : List Birth}
    (ok : births n N s c as = some t) : Safe n N t := by
  induction as generalizing s c with
  | nil => cases ok; exact h
  | cons a as ih =>
    obtain ⟨u,hu,ht⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (h.birthOK hu) ht

theorem Good.restored (h : Good n N pages p) (pos : 0 < key.credit) (le : key.credit ≤ N) :
    Good n N pages (paste n p b key marker pivot j z) := by
  intro i d hd
  change (p.dots ++ b.dots.map (Dot.carry n p.dots.length (key.credit-1)))[i]? = some d at hd
  by_cases lt : i < p.dots.length
  · rw [List.getElem?_append_left lt] at hd
    exact h hd
  rw [List.getElem?_append_right (Nat.le_of_not_gt lt),List.getElem?_map] at hd
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp hd
  have drop : min v.credit (key.credit-1) < N := by omega
  exact ⟨Nat.le_of_lt drop,fun eq => False.elim (Nat.ne_of_lt drop eq)⟩

theorem ordinary_lookup (h : b.ordinary n i = some d) : b.dots[i-n]? = some d := by
  unfold Board.ordinary at h
  split at h <;> simp_all

theorem Safe.travelOK (h : Safe n N s) {x z u j : Nat}
    (ok : travel n N s x z u j = some t) : Safe n N t ∧ s.now.dots.length < t.now.dots.length := by
  simp only [travel,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨_,_,k,hk,m,_,_,_,p,hp,v,hv,_,_,_,guardOK,rfl⟩ := ok
  have pos : 0 < k.credit := by
    apply Classical.byContradiction
    intro fail
    simp [guard,fail] at guardOK
  have len := (List.getElem?_eq_some_iff.mp (ordinary_lookup hv)).choose
  have grows : s.now.dots.length < (paste n p s.now k m v j z).dots.length := by
    simp only [paste,Board.close,List.length_append,List.length_map]
    omega
  exact ⟨⟨(h.past p (List.mem_of_getElem? hp)).restored pos (h.current (ordinary_lookup hk)).1,
    h.past,h.ordered,fun q hq => Nat.lt_trans (h.smaller q hq) grows⟩,grows⟩

theorem Safe.stepOK (h : Safe n N s) {a : Move} (ok : step n N s a = some t) :
    Safe n N t := by
  cases a with
  | travel => exact (h.travelOK ok).1
  | descend =>
    simp only [step,descend,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact ⟨h.current,h.past,h.ordered,h.smaller⟩
  | draw =>
    simp only [step,draw,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rest⟩ := ok
    apply Safe.batchOK _ rest
    exact ⟨h.current,h.past,h.ordered,h.smaller⟩

theorem Safe.runOK (h : Safe n N s) {as : List Move} (ok : run n N s as = some t) :
    Safe n N t := by
  induction as generalizing s with
  | nil => cases ok; exact h
  | cons a as ih =>
    obtain ⟨u,hu,ht⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (h.stepOK hu) ht

theorem reachable {as : List Move} (ok : run n N (seed n N) as = some t) :
    Safe n N t := by
  apply Safe.runOK _ ok
  constructor <;> simp [Good,seed,Board.close]

end TimeTravelZF.Inaccessible
