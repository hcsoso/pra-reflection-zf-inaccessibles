import TimeTravelZF.FreshRows

/-! Produce the geometric witnesses for a common roof and a bank. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

variable {L : Ledger} {s u : State} {N x k i j w : Nat}

theorem roofInBatch (N : Nat) (s : State) (lt : j < k) :
    RoofAt (roofs N k s) (s.now.dots.length+j) ∧
    ∀ i, i < s.now.dots.length+j → (roofs N k s).now.below i (s.now.dots.length+j) = true := by
  let b := roofs N j s
  let c := b.birth N none
  have m : Passage c (roofs N k s) id 0 := by
    have h := Minimum.intact_roofs (i := j+1) N s lt
    rw [Minimum.roofs_succ] at h
    exact ⟨Graded.of_preserves h.old 0,h.keep.page⟩
  have size : s.now.dots.length+j = b.now.dots.length := (Minimum.roofs_width N j s).symm
  rw [size]
  refine ⟨(new_roof N b).carry m,?_⟩
  intro i hi
  exact m.below (by simp [c,State.birth]; omega) (new_roof N b).bound (under_roof N hi)

theorem drawnRoof (ok : draw N s x k = some u) (lt : j < k) :
    RoofAt u (s.now.dots.length+k+j) ∧
    ∀ i, i < s.now.dots.length+k+j → u.now.below i (s.now.dots.length+k+j) = true := by
  rw [draw_result ok]
  let b := paidBoard N s x
  have h := roofInBatch N (inserts N k x b) lt
  rw [(insert_size N k x b).1] at h
  exact h

structure Scaffold (s : State) (x w : Nat) : Prop where
  base : x < s.now.dots.length
  roof : RoofAt s w
  lower : s.now.below x w = true
  ready : Regularity.Base s.now w

theorem scaffold (ok : draw N s x 3 = some u) :
    Scaffold u (s.now.dots.length+3) (s.now.dots.length+4) := by
  obtain ⟨a,_⟩ := drawnRoof (j := 0) ok (by decide)
  obtain ⟨b,above⟩ := drawnRoof (j := 1) ok (by decide)
  obtain ⟨c,upper⟩ := drawnRoof (j := 2) ok (by decide)
  refine ⟨a.bound,b,above _ (by omega),b.bound,?_⟩
  obtain ⟨d,hd,hr⟩ := c
  have high := upper (s.now.dots.length+4) (by omega)
  have valid := (List.getElem?_eq_some_iff.mp hd).choose
  have hm : s.now.dots.length+3+2 ∈ u.now.ceilings (s.now.dots.length+4) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr valid,by simp [Board.isRoof,hd,hr,high]⟩
  exact fun e => List.not_mem_nil (e ▸ hm)

theorem finishBank (le : L.length ≤ s.archive.length) (h : Scaffold s x w)
    (ok : draw N s w 1 = some u) :
    let M := stamp L s.archive.length .bank
    M.length ≤ u.archive.length ∧ BankAt M u x w s.now.dots.length := by
  let p := paidBoard N s w
  let v := p.birth N (some w)
  have pass := roof_pass N 1 v 0
  have live := Passage.of_draw ok 0
  have tag := new_tag (s := p) le N w .bank
  have edge := over_base (s := p) (i := w) N h.roof.bound
  refine ⟨?_,?_,live.toGraded.valid h.base,h.roof.carry live,
    live.below h.base h.roof.bound h.lower,?_⟩
  · rw [draw_result ok,stamp_length le]
    apply Nat.le_trans _ (archive_le pass)
    simp [v,p,State.birth,paidBoard]
  · rw [draw_result ok]
    exact tag.carry pass (Extends.refl _)
  · rw [draw_result ok]
    exact pass.below (i := w) (by
      have hh : w < p.now.dots.length := h.roof.bound
      simp only [v,State.birth,List.length_append,List.length_singleton]
      omega) tag.bound edge

theorem bankValue {check : EntryTest} {a : Frame}
    (b : BankAt L s x w i) :
    Valid N check L s (onBoard s.now a.rep a.nums banks)
      (.witness i (.slots [x,w,i])) := by
  apply Valid.ex b.tag.bound
  rw [actual_ex (key s.now.dots.length s.now.graph.same ∘ a.rep) a.nums _ rfl]
  exact .bank b

theorem commonValue {check : EntryTest} {a : Frame}
    (ok : draw N s x 1 = some u) (hi : a.rep i < s.now.dots.length)
    (hj : a.rep j < s.now.dots.length) :
    let r := s.now.dots.length+1
    Valid N check L u (onBoard u.now a.rep a.nums (common i j))
      (.witness r (.pair (.slots [r]) (.pair .atom .atom))) := by
  obtain ⟨roof,above⟩ := drawnRoof (j := 0) ok (by decide)
  have m := Passage.of_draw ok 0
  apply Valid.ex roof.bound
  rw [actual_ex (key u.now.dots.length u.now.graph.same ∘ a.rep) a.nums _ rfl]
  exact .conj (.roof roof) (.conj
    (.path (m.toGraded.valid hi) roof.bound (above _ (by omega)))
    (.path (m.toGraded.valid hj) roof.bound (above _ (by omega))))

end TimeTravelZF.Aux.Replay
