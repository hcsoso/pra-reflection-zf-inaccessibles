import TimeTravelZF.Graded

/-! Carry a concrete trip request, leaving its archived board and its pivot
literally fixed. The copied key and its credit belong to a particular slot. -/
set_option autoImplicit false
namespace TimeTravelZF.Game

variable {s u : State} {f : Nat → Nat} {N x z y t j r : Nat}

structure Passage (s u : State) (f : Nat → Nat) (r : Nat) : Prop extends Graded s.now u.now f r where
  page : ∀ {i : Nat} {p : Board}, s.archive[i]? = some p → u.archive[i]? = some p

namespace Passage
theorem of_draw (ok : draw N s x j = some u) (r : Nat) : Passage s u id r :=
  ⟨Graded.of_draw ok r, (retain_step (m := .draw x j) ok).page⟩

theorem of_trip (d : Travel s N x z y t j) {moves : List Move}
    (ok : run N (seed N) moves = some s) :
    Passage s d.out d.shift (d.key.credit - 1) :=
  ⟨Graded.carried d (recorded_run ok) (saturated_run ok), fun h => h⟩

theorem comp {v : State} {g : Nat → Nat} {q : Nat}
    (h : Passage s u f r) (k : Passage u v g q) :
    Passage s v (g ∘ f) (min r q) :=
  ⟨h.toGraded.comp k.toGraded, fun e => k.page (h.page e)⟩
end Passage

namespace Travel

theorem transport (d : Travel s N x z y t j) (h : Passage s u f r) :
    ∃ e : Travel u N (f x) (f z) (f y) (f t) j,
      e.past = d.past ∧ e.pivot = d.pivot ∧ e.image = f d.image ∧
      e.mark.hist = d.mark.hist.map f ∧ min d.key.credit r ≤ e.key.credit := by
  obtain ⟨key,hk,_⟩ := h.copy.lookup d.keyAt
  obtain ⟨upper,hz,_⟩ := h.copy.lookup d.upperAt
  obtain ⟨first,hy,_,hr,_⟩ := h.copy.lookup d.firstAt
  obtain ⟨mark,ht,tick,_,hist⟩ := h.copy.lookup d.markAt
  have page : u.archive[mark.tick]? = some d.past := by rw [tick]; exact h.page d.page
  have image : mark.hist[j]? = some (f d.image) := by rw [hist, List.getElem?_map, d.imageAt]; rfl
  exact ⟨⟨key,upper,first,mark,d.past,d.pivot,f d.image,hk,hz,hy,ht,
    h.toGraded.companion_map d.keyAt d.upperAt hk hz d.pair,hr.trans d.roof,
    h.toGraded.companion_map d.firstAt d.markAt hy ht d.markPair,page,d.pivotAt,image,d.full⟩,
    rfl,rfl,rfl,hist,h.funds d.keyAt hk⟩

/-- A transported return can consume one credit, re-enter the very same
page, and carry an argument of grade q. All the earlier parameter slots
are simultaneously identified with the corresponding carried points. -/
theorem resume {q : Nat} {moves : List Move} (d : Travel s N x z x z j)
    (hit : d.image = x) (funds : q + 1 ≤ d.key.credit)
    (h : Passage s u f r) (grade : q + 1 ≤ r)
    (ok : run N (seed N) moves = some u) :
    ∃ e : Travel u N (f x) (f z) (f x) (f z) j,
      e.past = d.past ∧
      run N (seed N) (moves ++ [.trip (f x) (f z) (f x) (f z) j]) = some e.out ∧
      (∀ m, Graded d.past e.out.now id m) ∧ Passage u e.out e.shift q ∧
      ∀ {a w v}, a ∈ d.pivot.hist → d.mark.hist[a]? = some w →
        u.now.same (f w) v = true → e.out.now.same a (e.shift v) = true := by
  obtain ⟨e,past,pivot,image,hist,credit⟩ := d.transport h
  have paid : q+1 ≤ e.key.credit := by omega
  obtain ⟨success,matchAll⟩ := e.oneReturn ok (by rw [image,hit]) paid
  have future := Passage.of_trip e ok
  refine ⟨e,past,success,fun m => past ▸ Graded.restored e (recorded_run ok) m,
    ⟨future.toGraded.weaken (by omega),future.page⟩,?_⟩
  intro a w v early coord eq
  apply matchAll (w := f w) (by rw [pivot]; exact early) _ eq
  rw [hist,List.getElem?_map,coord]
  rfl

end Travel
end TimeTravelZF.Game
