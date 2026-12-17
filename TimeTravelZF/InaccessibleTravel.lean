import TimeTravelZF.InaccessibleGame
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open GraphFacts
variable {p b : Board} {key marker pivot : Dot} {n j z i : Nat}

theorem fixed (count : Nat) (hi : i < n) : right n count i = i :=
  ite_eq_left hi

theorem right_inj (n count : Nat) {x y : Nat} (e : right n count x = right n count y) :
    x = y := by
  unfold right at e
  split at e <;> split at e <;> omega

theorem past_slot {d : Dot} (h : p.ordinary n i = some d) :
    (paste n p b key marker pivot j z).ordinary n i = some d := by
  unfold Board.ordinary at h ⊢
  split at h
  · contradiction
  next hi =>
    rw [ite_eq_right hi]
    simp only [paste,Board.close,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]

theorem future_slot {d : Dot} (h : b.ordinary n i = some d) :
    (paste n p b key marker pivot j z).ordinary n (right n p.dots.length i) =
      some (d.carry n p.dots.length (key.credit-1)) := by
  unfold Board.ordinary at h ⊢
  split at h
  · contradiction
  next hi =>
    rw [right,ite_eq_right hi,ite_eq_right (by omega : ¬ p.dots.length+i < n),
      show p.dots.length+i-n = p.dots.length+(i-n) by omega]
    simp only [paste,Board.close,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getElem?_map,h]
    rfl

theorem oldSlot (hi : i < p.width n) :
    i < (paste n p b key marker pivot j z).width n := by
  simp only [Board.width,paste,Board.close,List.length_append] at *
  omega

theorem newSlot (hi : i < b.width n) :
    right n p.dots.length i < (paste n p b key marker pivot j z).width n := by
  simp only [Board.width,paste,Board.close,List.length_append,List.length_map,right] at *
  split <;> omega

theorem disjoint (hi : i < p.width n) (hj : n ≤ j) : i < right n p.dots.length j := by
  unfold Board.width at hi
  rw [right,ite_eq_right (by omega : ¬ j < n)]
  omega

theorem automatic {a : Board} {e f : Dots.Edges} (hi : i < a.width n) (hj : j < a.width n)
    (level : a.level n i < a.level n j ∨
      (i < n ∧ n ≤ j ∧ a.level n i = a.level n j)) :
    (a.close n e f).below i j = true := by
  rw [Board.below,List.contains_iff_mem]
  exact down_of_arrow hi hj (List.mem_append_right _ (mem_select.mpr ⟨hi,hj,decide_eq_true level⟩))

/-- This characterizes the new generators, before path closure. -/
theorem bridge_sources {v : Nat} :
    (i,v) ∈ bridges n p b z ↔
      i < p.width n ∧ p.level n i ≤ b.level n z ∧ v = right n p.dots.length z := by
  constructor
  · intro h
    obtain ⟨k,hk,e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hk
    exact ⟨List.mem_range.mp h₁,of_decide_eq_true h₂,rfl⟩
  · rintro ⟨hi,hc,rfl⟩
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,decide_eq_true hc⟩,rfl⟩

theorem bridge (hi : i < p.width n) (hz : z < b.width n)
    (level : p.level n i ≤ b.level n z) :
    (paste n p b key marker pivot j z).below i (right n p.dots.length z) = true := by
  rw [Board.below,List.contains_iff_mem]
  apply down_of_arrow (oldSlot (b := b) (key := key) (marker := marker) (pivot := pivot) (j := j) (z := z) hi) (newSlot (p := p) (key := key) (marker := marker) (pivot := pivot) (j := j) (z := z) hz)
  exact List.mem_append_left _ (List.mem_append_right _ (bridge_sources.mpr ⟨hi,level,rfl⟩))

private theorem both {x y : Nat} (hx : x < p.width n) (hy : y < b.width n)
    (eq : (x,right n p.dots.length y) ∈ glue n p b key marker pivot j) :
    (paste n p b key marker pivot j z).same x (right n p.dots.length y) = true := by
  rw [Board.same,List.contains_iff_mem]
  exact same_of_glue (oldSlot (b := b) (key := key) (marker := marker) (pivot := pivot) (j := j) (z := z) hx) (newSlot (p := p) (key := key) (marker := marker) (pivot := pivot) (j := j) (z := z) hy) eq

theorem parameters {x y : Nat} (hx : x < p.width n) (hy : y < b.width n)
    (hp : pivot.hist[i]? = some x) (hk : key.hist[i]? = some y) :
    (paste n p b key marker pivot j z).same x (right n p.dots.length y) = true := by
  apply both hx hy
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_iff_getElem?.mpr ⟨i,List.getElem?_zip_eq_some.mpr
    ⟨hp,by rw [List.getElem?_map,hk]; rfl⟩⟩

theorem lower_match {y : Nat} (hi : i < p.width n) (hy : y < b.width n)
    (hm : marker.hist[i]? = some y) (lower : p.below i j = true) :
    (paste n p b key marker pivot j z).same i (right n p.dots.length y) = true := by
  apply both hi hy
  apply List.mem_append_right
  refine List.mem_map.mpr ⟨(i,y),List.mem_filter.mpr ⟨?_,lower⟩,rfl⟩
  exact List.mem_iff_getElem?.mpr ⟨i,List.getElem?_zip_eq_some.mpr
    ⟨List.getElem?_range hi,hm⟩⟩

end TimeTravelZF.Inaccessible
