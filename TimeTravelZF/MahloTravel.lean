import TimeTravelZF.MahloGame

set_option autoImplicit false
namespace TimeTravelZF.Mahlo
open GraphFacts

theorem right_zero (w : Nat) : right w 0 = 0 := rfl

theorem right_inj (w : Nat) {i j : Nat} (e : right w i = right w j) : i = j := by
  unfold right at e
  split at e <;> split at e <;> omega

variable {p b : Board} {key marker pivot : Dot} {j z i : Nat} {cap : Option Nat}

theorem past_slot {d : Dot} (h : p.dots[i]? = some d) :
    (paste p b key marker pivot j z cap).dots[i]? = some d := by
  simp only [paste,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]

theorem future_slot {d : Dot} (pos : 0 < i) (h : b.dots[i]? = some d)
    (hw : 0 < p.dots.length) :
    (paste p b key marker pivot j z cap).dots[right p.dots.length i]? =
      some (d.carry p.dots.length (key.credit-1)) := by
  have e : right p.dots.length i = p.dots.length + (i-1) := by
    unfold right; split <;> omega
  simp only [paste,e,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_tail,Nat.sub_add_cancel pos,h]
  rfl

theorem bridge (hi : i < p.dots.length) (region : cap.all (p.below i) = true)
    (hz : z < b.dots.length) :
    (paste p b key marker pivot j z cap).below i (right p.dots.length z) = true := by
  simp only [Board.below,paste,List.contains_iff_mem]
  apply down_of_arrow
  · simp only [List.length_append]; omega
  · simp only [List.length_append,List.length_map,List.length_tail,right]
    split <;> omega
  · exact List.mem_append_right _ (List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,region⟩,rfl⟩)

/-- Exactly the eligible sources contribute new bridge generators.
Other paths may still arise by transitive closure. -/
theorem bridge_sources {v : Nat} :
    (i,v) ∈ (p.region cap).map (·,right p.dots.length z) ↔
      i < p.dots.length ∧ cap.all (p.below i) = true ∧ v = right p.dots.length z := by
  constructor
  · intro h
    obtain ⟨k,hk,e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hk
    exact ⟨List.mem_range.mp h₁,h₂,rfl⟩
  · rintro ⟨hi,hc,rfl⟩
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,hc⟩,rfl⟩

theorem below_key (hi : i < p.dots.length) (h : p.below i 0 = true)
    (hz : z < b.dots.length) :
    (paste p b key marker pivot z z (some 0)).below i (right p.dots.length z) = true :=
  bridge hi h hz

private theorem both {x y : Nat} (hx : x < p.dots.length) (hy : y < b.dots.length)
    (eq : (x,right p.dots.length y) ∈ glue p b key marker pivot j) :
    (paste p b key marker pivot j z cap).same x (right p.dots.length y) = true := by
  simp only [Board.same,paste,List.contains_iff_mem]
  apply same_of_glue _ _ eq
  · simp only [List.length_append]; omega
  · simp only [List.length_append,List.length_map,List.length_tail,right]
    split <;> omega

theorem parameters {x y : Nat} (hx : x < p.dots.length) (hy : y < b.dots.length)
    (hp : pivot.hist[i]? = some x) (hk : key.hist[i]? = some y) :
    (paste p b key marker pivot j z cap).same x (right p.dots.length y) = true := by
  apply both hx hy
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_iff_getElem?.mpr ⟨i,List.getElem?_zip_eq_some.mpr
    ⟨hp,by rw [List.getElem?_map,hk]; rfl⟩⟩

theorem lower_match {y : Nat} (hi : i < p.dots.length) (hy : y < b.dots.length)
    (hm : marker.hist[i]? = some y) (lower : p.below i j = true) :
    (paste p b key marker pivot j z cap).same i (right p.dots.length y) = true := by
  apply both hi hy
  apply List.mem_append_right
  refine List.mem_map.mpr ⟨(i,y),List.mem_filter.mpr ⟨?_,lower⟩,rfl⟩
  exact List.mem_iff_getElem?.mpr ⟨i,List.getElem?_zip_eq_some.mpr
    ⟨List.getElem?_range hi,hm⟩⟩

def firstPlay : List Move :=
  [.draw [.plain (some 0),.plain none,.boundary 0],
   .draw [.plain (some 0),.plain none],
   .travel ⟨3,3,some 0⟩ 5 3]

/-- The left page has K and four ordinary slots. The right copies of
x,a,b,y are slots 5,6,7,8. The two copies of b must remain distinct. -/
def firstTest : Bool :=
  match run 2 (seed 1 2) firstPlay with
  | none => false
  | some s =>
    let b := s.now
    b.same 1 5 && b.same 2 6 && b.below 3 4 && b.below 4 7 &&
    b.below 7 8 && b.below 8 0 && !b.same 3 7 && !b.below 2 7 &&
    b.dots[3]?.map Dot.credit == some 2 && b.dots[7]?.map Dot.credit == some 1

#guard firstTest
#guard !(legal 0 2 [.draw [.boundary 0]])
#guard !(legal 1 2 [.draw [.boundary 0,.boundary 1]])
#guard legal 2 2 [.draw [.boundary 0,.boundary 1]]
#guard !(legal 1 2 [.draw [.plain none],.draw [.plain none],.travel ⟨1,2,none⟩ 2 1])

end TimeTravelZF.Mahlo
