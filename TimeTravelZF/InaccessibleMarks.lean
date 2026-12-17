import TimeTravelZF.InaccessibleArchive
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open GraphFacts
variable {p b : Board} {key marker pivot : Dot} {n j z i : Nat}

variable {N x : Nat} {s t : State} {pages : List Board} {d : Dot}

structure PairAt (n N : Nat) (pages : List Board) (b : Board) (x z : Nat) : Prop where
  valid : ∃ k m p j v, b.ordinary n x = some k ∧ b.ordinary n z = some m ∧
    m.roof = true ∧ pages[m.tick]? = some p ∧ p.ordinary n j = some v ∧
    v.credit = N ∧ v.tick = k.tick ∧ m.hist[j]? = some x ∧
    ∀ i < j, ∃ y, y < b.width n ∧ k.hist[i]? = some y

def Marked (n N : Nat) (pages : List Board) (b : Board) : Prop :=
  ∀ ⦃x z⦄, (x,z) ∈ b.marks → PairAt n N pages b x z

def Diagonal (n : Nat) (b : Board) := ∀ x < b.width n, b.same x x = true

theorem closeDiagonal (n : Nat) (b : Board) (g a : Dots.Edges) :
    Diagonal n (b.close n g a) := by
  intro x hx
  rw [Board.same,List.contains_iff_mem]
  exact same_refl hx

theorem slot_bound (h : b.ordinary n i = some d) : n ≤ i ∧ i < b.width n := by
  have lt := (List.getElem?_eq_some_iff.mp (ordinary_lookup h)).choose
  unfold Board.ordinary at h
  unfold Board.width
  split at h <;> first | contradiction | omega

theorem leftLookup {a : Board} {ds : List Dot} (e : a.dots = b.dots ++ ds)
    (h : b.ordinary n i = some d) : a.ordinary n i = some d := by
  have lt := (List.getElem?_eq_some_iff.mp (ordinary_lookup h)).choose
  rw [Board.ordinary,e,List.getElem?_append_left lt]
  exact h

theorem PairAt.extend (h : PairAt n N pages b x z) {a : Board} {ds : List Dot}
    (e : a.dots = b.dots ++ ds) (extra : List Board) : PairAt n N (pages ++ extra) a x z := by
  obtain ⟨k,m,q,j,v,hk,hm,r,hq,hv,c,tick,atx,hist⟩ := h.valid
  refine ⟨k,m,q,j,v,leftLookup e hk,leftLookup e hm,r,?_,hv,c,tick,atx,?_⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hq).choose,hq]
  · intro i hi
    obtain ⟨y,hy,ey⟩ := hist i hi
    refine ⟨y,?_,ey⟩
    simp only [Board.width,e,List.length_append] at *
    omega

theorem Marked.pasteOK (l : Marked n N pages p) (r : Marked n N pages b) :
    Marked n N pages (paste n p b key marker pivot j z) := by
  intro x y edge
  rcases List.mem_append.mp edge with old | copied
  · have h := (l old).extend (a := paste n p b key marker pivot j z)
      (ds := b.dots.map (Dot.carry n p.dots.length (key.credit-1))) rfl []
    rw [List.append_nil] at h
    exact h
  obtain ⟨⟨u,w⟩,hw,eq⟩ := List.mem_map.mp copied
  cases eq
  obtain ⟨k,m,q,i,v,hk,hm,roof,hq,hv,c,tick,atx,hist⟩ := (r hw).valid
  refine ⟨_,_,q,i,v,future_slot hk,future_slot hm,roof,hq,hv,c,tick,?_,?_⟩
  · simp only [Dot.carry,List.getElem?_map,atx,Option.map_some]
  · intro a ha
    obtain ⟨y,hy,ey⟩ := hist a ha
    exact ⟨_,newSlot hy,by simp only [Dot.carry,List.getElem?_map,ey,Option.map_some]⟩

structure Ready (n N : Nat) (s : State) : Prop where
  safe : Safe n N s
  diagonal : Diagonal n s.now
  marked : Marked n N s.pages s.now
  saved : ∀ p ∈ s.pages, Marked n N s.pages p

def LastFull (n N : Nat) (b : Board) :=
  ∃ d, b.ordinary n (b.width n - 1) = some d ∧ d.credit = N

theorem lastOrdinary {a : Board} (e : a.dots = b.dots ++ [d]) :
    a.ordinary n (b.width n) = some d := by
  simp [Board.ordinary,Board.width,e]

theorem Ready.birthOK (h : Ready n N s) {c : Bool} {a : Birth}
    (prev : c = true → LastFull n N s.now) (ok : birth n N s c a = some t) :
    Ready n N t ∧ LastFull n N t.now := by
  have safe := h.safe.birthOK ok
  simp only [birth,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨⟨l,r,edges⟩,_,rfl⟩ := ok
  let b := s.now
  let d : Dot := ⟨l,r,s.pages.length,N,List.range (b.width n)⟩
  refine ⟨⟨safe,closeDiagonal _ _ _ _,?_,?_⟩,?_⟩
  · intro x y edge
    rcases List.mem_append.mp edge with old | new
    · exact (h.marked old).extend (ds := [d]) rfl [s.now]
    · split at new
      next cond =>
        simp only [Bool.and_eq_true] at cond
        obtain ⟨v,hv,hc⟩ := prev cond.1.1
        have bounds := slot_bound hv
        have full := (h.safe.current (ordinary_lookup hv)).2 hc
        have len : v.hist = List.range (s.now.width n-1) := by
          rw [full.1,Nat.add_sub_of_le bounds.1]
        cases List.mem_singleton.mp new
        refine ⟨v,d,s.now,_,v,leftLookup (ds := [d]) rfl hv,
          lastOrdinary (b := s.now) (d := d) rfl,cond.1.2,by simp [d],hv,hc,rfl,
          List.getElem?_range bounds.2,?_⟩
        intro i hi
        refine ⟨i,?_,by rw [len]; exact List.getElem?_range hi⟩
        simp only [Board.width,Board.close,List.length_append] at *
        omega
      next => contradiction
  · intro q hq x y edge
    rcases List.mem_append.mp hq with old | last
    · exact (h.saved q old edge).extend (ds := []) (List.append_nil _).symm [s.now]
    · obtain rfl := List.mem_singleton.mp last
      exact (h.marked edge).extend (ds := []) (List.append_nil _).symm [s.now]
  · refine ⟨d,?_,rfl⟩
    simp only [Board.width,Board.close,List.length_append,List.length_cons,List.length_nil,
      ← Nat.add_assoc,Nat.add_sub_cancel]
    exact lastOrdinary (b := s.now) (d := d) rfl

end TimeTravelZF.Inaccessible
