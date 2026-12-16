import TimeTravelZF.TriggerInput

/-! A membership certificate at the labelled insert must be a seal.
Its hidden argument may differ from the supplied representative, but
their point names coincide. Only the exact saved key opens the seal. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Trigger
open Game

variable {N v k : Nat} {s : State} {L : Ledger} {C : ZF.Formula}
    {params : List Nat} {check : EntryTest} {e no : Evidence} {moves : List Move}
    {x y : Ref}

theorem Support.left_tag (h : Support N v k s L C params .left) :
    Tagged L s v (.insert C params) := by
  obtain ⟨_,_,hp⟩ := h.page
  simp only [pageTest,specialTest,Bool.and_eq_true,decide_eq_true_eq] at hp
  exact ⟨_,h.last,rfl,hp.2.1⟩

theorem open_member (ok : run N (seed N) moves = some s)
    (h : Support N v k s L C params .left)
    (mem : Valid N check L s (.mem x y) e) (target : y = pt s v)
    (denied : ∀ i, x = pt s i → Valid N check L s (.neg (instanceAt s i params C)) no) :
    ∃ m c, openCall N s v (v+1) e no = some (m,c) ∧ Delivered N check L (moves ++ [m]) c := by
  have tag := h.left_tag
  cases mem with
  | member _ _ _ simple =>
    cases simple with
    | roof r => exact (tag.notRoof r ok target.symm).elim
    | row label _ _ => cases tag.agrees label ok target.symm
    | bank label _ => cases tag.agrees label ok target.symm
  | @sealedMem _ K _ f a j i t D ps ρ yes b p inc data stored =>
    have same : pt s (f j) = pt s t := congrArg Ref.point (point_eq (saturated_run ok) p.location)
    have label := tag.agrees (data.liveTag inc ok) ok (same.trans target).symm
    cases label
    have sat := saturated_run ok
    have ht : t < s.now.dots.length := by
      have edge := p.path
      obtain ⟨_,_,g⟩ := sat
      rw [Board.below,g,List.contains_iff_mem] at edge
      exact (GraphFacts.down_bounds edge).2
    have hit := pt_same sat ht h.valid target
    apply openCall_correct p ok inc data stored h.last h.key (consecutive N v k false)
      hit (by change sourceGrade (F.embed C) + 2 ≤ N; have paid := h.paid; omega)
      (coords params) _ (denied i rfl)
    intro l hl
    have width := data.width
    have lt := h.coord (i := l) (by omega)
    exact ⟨coords params l,List.getElem?_range lt,sat.refl (Nat.lt_trans lt h.valid)⟩

theorem open_left (ok : run N (seed N) moves = some s)
    (h : Support N v k s L C params .left) {i : Nat}
    (mem : Valid N check L s (.mem (pt s i) (pt s v)) e)
    (denied : Valid N check L s (.neg (instanceAt s i params C)) no) :
    ∃ m c, openCall N s v (v+1) e no = some (m,c) ∧ Delivered N check L (moves ++ [m]) c := by
  apply open_member ok h mem rfl
  intro j eq
  have pointEq := Ref.point.inj eq
  have same : point s.now ∘ ZF.push i (coords params) =
      point s.now ∘ ZF.push j (coords params) := by
    funext n
    cases n with
    | zero => exact pointEq
    | succ => rfl
  change Valid N check L s (.neg (actual (point s.now ∘ ZF.push j (coords params)) []
    (F.embed C))) no
  rw [← same]
  exact denied

end TimeTravelZF.Aux.Replay.Trigger
