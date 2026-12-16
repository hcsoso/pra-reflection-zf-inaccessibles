import TimeTravelZF.ReplayDriver

/-! Label a fresh birth at its archive tick. Gaps in the ledger come
from earlier unlabelled draws. Old lookups are never overwritten. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game GraphFacts

def stamp (L : Ledger) (tick : Nat) (tag : Label) : Ledger :=
  (L ++ List.replicate (tick-L.length) none) ++ [some tag]

variable {L : Ledger} {s u : State} {N x k i j tick : Nat}

theorem stamp_ext (L : Ledger) (tick : Nat) (tag : Label) :
    Extends L (stamp L tick tag) :=
  Extends.trans (Extends.append L (List.replicate (tick-L.length) none)) (Extends.append _ [some tag])

theorem stamp_length (le : L.length ≤ tick) (tag : Label) :
    (stamp L tick tag).length = tick+1 := by
  simp only [stamp,List.length_append,List.length_replicate,List.length_singleton]
  omega

theorem stamp_at (le : L.length ≤ tick) (tag : Label) :
    (stamp L tick tag)[tick]? = some (some tag) := by
  have size : (L ++ List.replicate (tick-L.length) none).length = tick := by
    simp only [List.length_append,List.length_replicate]
    omega
  rw [stamp,List.getElem?_append_right (Nat.le_of_eq size),size,Nat.sub_self]
  rfl

def paidBoard (N : Nat) (s : State) (x : Nat) : State :=
  {s with now := {s.now with
    budget := if s.now.budget == 1 then N else s.now.budget-1
    pointer := if s.now.budget == 1 then some x else s.now.pointer}}

theorem draw_result (ok : draw N s x k = some u) :
    u = roofs N k (inserts N k x (paidBoard N s x)) := by
  simp only [draw,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  rfl

theorem paid_pass (N : Nat) (s : State) (x r : Nat) :
    Passage s (paidBoard N s x) id r :=
  ⟨Graded.of_preserves (a := s.now) (b := (paidBoard N s x).now)
    ⟨Nat.le_refl _,fun h => h,fun _ _ h => h,fun _ _ h => h⟩ r,fun h => h⟩

theorem birth_pass (N : Nat) (s : State) (base : Option Nat) (r : Nat) :
    Passage s (s.birth N base) id r := by
  refine ⟨Graded.of_preserves (Regularity.preserves_birth s N base) r,?_⟩
  intro a b h
  simp only [State.birth,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]

theorem roof_pass (N k : Nat) (s : State) (r : Nat) :
    Passage s (roofs N k s) id r := by
  have h := Minimum.intact_roofs (i := 0) N s (Nat.zero_le k)
  exact ⟨Graded.of_preserves h.old r,h.keep.page⟩

theorem archive_le {r : Nat} {f : Nat → Nat} (m : Passage s u f r) :
    s.archive.length ≤ u.archive.length := by
  apply Nat.le_of_not_gt
  intro lt
  have h := m.page (List.getElem?_eq_getElem lt)
  simp at h

theorem new_tag (le : L.length ≤ s.archive.length) (N x : Nat) (tag : Label) :
    Tagged (stamp L s.archive.length tag) (s.birth N (some x)) s.now.dots.length tag := by
  refine ⟨⟨false,s.archive.length,N,List.range s.now.dots.length⟩,?_,rfl,stamp_at le tag⟩
  simp [State.birth]

theorem new_roof (N : Nat) (s : State) : RoofAt (s.birth N none) s.now.dots.length := by
  refine ⟨⟨true,s.archive.length,N,List.range s.now.dots.length⟩,?_,rfl⟩
  simp [State.birth]

theorem under_roof (N : Nat) (hi : i < s.now.dots.length) :
    (s.birth N none).now.below i s.now.dots.length = true := by
  simp only [Board.below,State.birth,List.contains_iff_mem]
  exact down_of_arrow (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _)
    (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))

theorem over_base (N : Nat) (hi : i < s.now.dots.length) :
    (s.birth N (some i)).now.below i s.now.dots.length = true := by
  simp only [Board.below,State.birth,List.contains_iff_mem]
  exact down_of_arrow (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _)
    (List.mem_append_right _ (List.mem_cons_self ..))

theorem under_ceiling (N : Nat) (roof : RoofAt s j) (edge : s.now.below i j = true) :
    (s.birth N (some i)).now.below s.now.dots.length j = true := by
  have hj := roof.bound
  obtain ⟨d,hd,hr⟩ := roof
  have mem : j ∈ s.now.ceilings i := by
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hj,by simp [Board.isRoof,hd,hr,edge]⟩
  simp only [Board.below,State.birth,List.contains_iff_mem]
  exact down_of_arrow (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hj)
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,mem,rfl⟩)))

theorem chain_snoc (N n x : Nat) (s : State) :
    inserts N (n+2) x s = (inserts N (n+1) x s).birth N (some (s.now.dots.length+n)) := by
  induction n generalizing s x with
  | zero => rfl
  | succ n ih =>
    rw [inserts,ih]
    have eq : (s.birth N (some x)).now.dots.length+n = s.now.dots.length+(n+1) := by
      simp [State.birth]; omega
    rw [eq]
    rfl

theorem insert_size (N n x : Nat) (s : State) :
    (inserts N n x s).now.dots.length = s.now.dots.length+n ∧
    (inserts N n x s).archive.length = s.archive.length+n := by
  induction n generalizing s x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [inserts]
    obtain ⟨a,b⟩ := ih s.now.dots.length (s.birth N (some x))
    simp only [State.birth,List.length_append,List.length_singleton] at a b ⊢
    constructor <;> omega

end TimeTravelZF.Aux.Replay
