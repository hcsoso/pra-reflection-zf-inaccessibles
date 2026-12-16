import TimeTravelZF.Passage
import TimeTravelZF.Minimum

/-! The source of a saved pair is a draw in a finite play. Its frozen
page ends at an intermediate birth, before the second designated roof.
Only the live embedding changes in transport. -/
set_option autoImplicit false
namespace TimeTravelZF.Game
open Minimum

structure Batch (N : Nat) where
  pre : List Move
  before : State
  after : State
  x : Nat
  k : Nat
  j : Nat
  reach : run N (seed N) pre = some before
  drawn : draw N before x (k+2) = some after
  inside : j ≤ k

namespace Batch
variable {N : Nat} (b : Batch N)
def base := start N b.before b.x b.k
def first := slot b.base b.j
def frozen := roofs N (b.j+1) b.base

abbrev Saved (s : State) (f : Nat → Nat) := Pair N b.base s b.j f

theorem fresh : ∃ p : b.Saved b.after id, p.travel.key.credit = N :=
  fresh_pair b.drawn b.inside

variable {b} {s u : State} {f g : Nat → Nat} {r : Nat}

theorem carry (p : b.Saved s f) (h : Passage s u g r) :
    ∃ q : b.Saved u (g ∘ f), min p.travel.key.credit r ≤ q.travel.key.credit := by
  obtain ⟨d,page,pivot,image,hist,credit⟩ := p.travel.transport h
  refine ⟨⟨d,?_,page.trans p.page,?_,?_,fun e => h.page (p.archive e)⟩,credit⟩
  · rw [image,p.image]; rfl
  · rw [pivot,p.hist]
  · rw [hist,p.mark,List.map_map]

/-- Returning restores the saved prefix at every grade, including its
control state. The current argument only needs grade r. -/
theorem enter {moves : List Move} (p : b.Saved s f)
    (ok : run N (seed N) moves = some s) (paid : r + 1 ≤ p.travel.key.credit) :
    run N (seed N) (moves ++ [Pair.move (b := b.base) (j := b.j) (f := f)]) = some p.travel.out ∧
    (∀ m, Passage b.frozen p.travel.out id m) ∧
    p.travel.out.now.budget = b.frozen.now.budget ∧
    p.travel.out.now.pointer = b.frozen.now.pointer ∧
    Passage s p.travel.out p.travel.shift r ∧
    ∀ {a v}, a < b.first → s.now.same (f a) v = true →
      p.travel.out.now.same a (p.travel.shift v) = true := by
  obtain ⟨intact,counter,pin⟩ := p.restored ok
  obtain ⟨play,aligned⟩ := p.travel.oneReturn ok p.image paid
  have future := Passage.of_trip p.travel ok
  refine ⟨play,fun m => ⟨Graded.of_preserves intact.2 m,intact.1.page⟩,counter,pin,
    ⟨future.toGraded.weaken (by omega),future.page⟩,?_⟩
  intro a v ha eq
  apply aligned (w := f a) _ _ eq
  · rw [p.hist]; exact List.mem_range.mpr ha
  · unfold first at ha
    rw [p.mark,List.getElem?_map,List.getElem?_range (Nat.lt_succ_of_lt ha)]
    rfl

/-- A seal locates two points on the frozen page. It asks for no live
credit. The payload's separate validity test is made on b.frozen. -/
structure Seal (b : Batch N) (s : State) (f : Nat → Nat) (a j v target : Nat) where
  pair : b.Saved s f
  pivot : Dot
  atPivot : b.frozen.now.dots[j]? = some pivot
  full : pivot.credit = N
  lower : b.frozen.now.below a j = true
  early : a < b.first + 1
  index : j < b.first + 1
  member : s.now.same (f a) v = true
  location : s.now.same (f j) target = true
  path : s.now.below v target = true

variable {a j v target : Nat}

private theorem bounds {i k : Nat} (sat : s.now.Saturated) (eq : s.now.same i k = true) :
    i < s.now.dots.length ∧ k < s.now.dots.length := by
  obtain ⟨_,_,e⟩ := sat
  rw [Board.same,e,List.contains_iff_mem] at eq
  exact GraphFacts.same_bounds eq

theorem carrySeal (p : b.Seal s f a j v target) (sat : s.now.Saturated)
    (h : Passage s u g r) :
    ∃ q : b.Seal u (g ∘ f) a j (g v) (g target), q.pivot = p.pivot := by
  obtain ⟨q,_⟩ := carry p.pair h
  obtain ⟨ha,hv⟩ := bounds sat p.member
  obtain ⟨hj,ht⟩ := bounds sat p.location
  exact ⟨⟨q,p.pivot,p.atPivot,p.full,p.lower,p.early,p.index,
    h.same ha hv p.member,h.same hj ht p.location,h.below hv ht p.path⟩,rfl⟩

/-- The paying key can be distinct from the sealed point's representative.
Its own ordered history supplies the parameter comparison. -/
theorem openSealed {moves : List Move} {x z : Nat} {key upper : Dot}
    (p : b.Seal s f a j v target) (ok : run N (seed N) moves = some s)
    (hk : s.now.dots[x]? = some key) (hz : s.now.dots[z]? = some upper)
    (pair : companion x key upper = true) (hit : s.now.same target x = true)
    (paid : r+2 ≤ key.credit) :
    ∃ d : Travel s N x z (f b.first) (f (b.first+1)) j,
      d.past = b.frozen.now ∧ d.pivot = p.pivot ∧
      run N (seed N) (moves ++ [.trip x z (f b.first) (f (b.first+1)) j]) = some d.out ∧
      p.pivot.tick = key.tick ∧ d.out.now.same a (d.shift v) = true ∧
      (∀ m, Passage b.frozen d.out id m) ∧ Passage s d.out d.shift (r+1) ∧
      ∀ {i w arg : Nat}, key.hist[i]? = some w → s.now.same w arg = true →
        ∃ c, p.pivot.hist[i]? = some c ∧ d.out.now.same c (d.shift arg) = true := by
  let t := p.pair.travel
  have page : t.past = b.frozen.now := p.pair.page
  have coord : ∀ i, i < b.first+1 → t.mark.hist[i]? = some (f i) := by
    intro i hi
    rw [show t.mark.hist = (List.range (b.first+1)).map f from p.pair.mark,
      List.getElem?_map,List.getElem?_range hi]
    rfl
  let d : Travel s N x z (f b.first) (f (b.first+1)) j :=
    ⟨key,upper,t.first,t.mark,b.frozen.now,p.pivot,f j,hk,hz,t.firstAt,t.markAt,pair,
      t.roof,t.markPair,t.page.trans (congrArg some page),p.atPivot,coord j p.index,p.full⟩
  obtain ⟨play,ticks,matched,params,_⟩ :=
    d.openSeal ok paid p.location hit p.lower (coord a p.early) p.member
  have future := Passage.of_trip d ok
  exact ⟨d,rfl,rfl,play,ticks,matched,
    fun m => ⟨Graded.restored d (recorded_run ok) m,fun e => p.pair.archive e⟩,
    ⟨future.toGraded.weaken (show r+1 ≤ key.credit-1 by omega),future.page⟩,params⟩

end Batch
end TimeTravelZF.Game
