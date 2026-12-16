import TimeTravelZF.ReplayValue

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

variable {N r : Nat} {check : EntryTest} {L M : Ledger} {s u : State}
  {f g : Nat → Nat} {A : Body} {e : Evidence} {b : Batch N} {w : Frame}

theorem send_pt (h : Passage s u g r) (sa : s.now.Saturated) (sb : u.now.Saturated)
    {i : Nat} (hi : i < s.now.dots.length) :
    (pt s i).send (point u.now ∘ g) = pt u (g i) :=
  congrArg Ref.point (point_map h.toGraded sa sb hi)

theorem Frame.grade (w : Frame) (s : State) (f : Nat → Nat) :
    (w.expected s f).grade = sourceGrade w.hole := grade_close _ _ _

theorem Ready.carry (h : Ready b s f w) (m : Passage s u g r) :
    Ready b u (g ∘ f) w :=
  ⟨h.width,h.numbers,h.early,fun i hi => m.toGraded.valid (h.live i hi)⟩

theorem Ready.send (h : Ready b s f w) (m : Passage s u g r)
    (sa : s.now.Saturated) (sb : u.now.Saturated) :
    (w.expected s f).send (point u.now ∘ g) = w.expected u (g ∘ f) :=
  send_onBoard m.toGraded sa sb w.hole (f ∘ w.rep) w.nums h.live

private theorem sameBounds (sa : s.now.Saturated) {i j : Nat} (h : s.now.same i j = true) :
    i < s.now.dots.length ∧ j < s.now.dots.length := by
  obtain ⟨_,_,eq⟩ := sa
  rw [Board.same,eq,List.contains_iff_mem] at h
  exact GraphFacts.same_bounds h

/-- Lemma 4.1. The entry test is fixed throughout. No stability of the
test under arbitrary changes to the page or ledger is assumed. -/
theorem Valid.transport (v : Valid N check L s A e) (m : Passage s u g r)
    (sa : s.now.Saturated) (sb : u.now.Saturated) (ext : Extends L M)
    (grade : A.grade ≤ r) :
    Valid N check M u (A.send (point u.now ∘ g)) (e.send g) := by
  induction v with
  | equal hi hj eq =>
    rw [Body.send,send_pt m sa sb hi,send_pt m sa sb hj]
    exact .equal (m.toGraded.valid hi) (m.toGraded.valid hj) (m.same hi hj eq)
  | path hi hj path =>
    rw [Body.send,send_pt m sa sb hi,send_pt m sa sb hj]
    exact .path (m.toGraded.valid hi) (m.toGraded.valid hj) (m.below hi hj path)
  | roof h =>
    rw [Body.send,send_pt m sa sb h.bound]
    exact .roof (h.carry m)
  | row h =>
    rw [Body.send,send_pt m sa sb h.tag.bound]
    exact .row (h.carry m ext)
  | bank h =>
    rw [Body.send,send_pt m sa sb h.tag.bound]
    exact .bank (h.carry m ext)
  | member hi hj path cert =>
    rw [Body.send,send_pt m sa sb hi,send_pt m sa sb hj]
    exact .member (m.toGraded.valid hi) (m.toGraded.valid hj)
      (m.below hi hj path) (cert.carry m ext)
  | sealedMem p inc frozen old _ =>
    obtain ⟨q,pivot⟩ := Batch.carrySeal p sa m
    rw [Body.send,send_pt m sa sb (sameBounds sa p.member).2,
      send_pt m sa sb (sameBounds sa p.location).2]
    exact .sealedMem q (inc.trans ext)
      ⟨frozen.tag,frozen.width,by rw [pivot]; exact frozen.atBirth,frozen.valid⟩ old
  | numEq => exact .numEq
  | lt h => exact .lt h
  | conj _ _ l k =>
    rw [Body.grade,Nat.max_le] at grade
    exact .conj (l m sa ext grade.1) (k m sa ext grade.2)
  | ex hi _ ih =>
    simp only [Body.grade] at grade
    have a := ih m sa ext (by rw [Body.grade_obj]; exact grade)
    rw [Body.send_obj,point_map m.toGraded sa sb hi] at a
    exact .ex (m.toGraded.valid hi) a
  | exN _ ih =>
    have a := ih m sa ext (by rw [Body.grade_num]; exact grade)
    rw [Body.send_num] at a
    exact .exN a
  | ret p inc ready paid entry slots _ =>
    obtain ⟨q,c⟩ := Batch.carry p m
    rw [Body.grade,Frame.grade] at grade
    rw [Body.send,ready.send m sa sb]
    exact .ret q (inc.trans ext) (ready.carry m) (by omega) entry slots

theorem Valid.representatives {ρ σ : Nat → Nat} {ns : List Nat} {B : F}
    (v : Valid N check L s (onBoard s.now ρ ns B) e) (sat : s.now.Saturated)
    (h : ∀ i, i < B.obj → s.now.same (ρ i) (σ i) = true) :
    Valid N check L s (onBoard s.now σ ns B) e := by
  rw [← onBoard_congr sat B ρ σ ns h]
  exact v

end TimeTravelZF.Aux.Replay
