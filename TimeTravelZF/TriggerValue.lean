import TimeTravelZF.TriggerHole

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Trigger
open Game

variable {N i b a x v : Nat} {s u : State} {L : Ledger} {w : Frame} {C : ZF.Formula}
  {test : EntryTest} {moves : List Move} {e l r : Evidence} {t : Trigger}

/-- The new first slot is inside the original existential. -/
def answer (s : State) (w : Frame) (v : Nat) (C : ZF.Formula) (t : Trigger) :=
  (actual (ZF.push (point s.now v) (point s.now ∘ w.rep)) w.nums (hole C t)).neg

theorem independent (C : ZF.Formula) (t : Trigger) (ρ : Nat → Ref) (ν μ : Nat → Expr) :
    close ρ ν (hole C t) = close ρ μ (hole C t) := by
  have pureF (D : ZF.Formula) (σ : Nat → Ref) :
      close σ ν (F.embed D) = close σ μ (F.embed D) := by
    induction D generalizing σ <;> simp [F.embed,close, *]
  cases t <;> simp only [hole,Relation.atPair,F.embed_rename,close,pureF]

def frame (w : Frame) (v : Nat) (C : ZF.Formula) (t : Trigger)
    (kind : EntryKind) (code : Nat) (data : List Nat) : Frame :=
  ⟨kind,code,data,hole C t,v :: w.reps,[]⟩

theorem expected (s : State) (w : Frame) (v : Nat) (C : ZF.Formula) (t : Trigger)
    (kind : EntryKind) (code : Nat) (data : List Nat) :
    ((frame w v C t kind code data).expected s id).neg = answer s w v C t := by
  have eq : point s.now ∘ (id ∘ (frame w v C t kind code data).rep) =
      ZF.push (point s.now v) (point s.now ∘ w.rep) := by
    funext j
    cases j <;> rfl
  unfold answer
  rw [← eq]
  exact congrArg Body.neg (independent C t _ _ _)

/-- No dependencies are saved. A successful gate gives a denial with
exactly the interface needed inside the original witness. -/
theorem save {kind : EntryKind} {code : Nat} {data : List Nat}
    (ok : run N (seed N) moves = some s) (base : Regularity.Base s.now x)
    (room : 1 < s.now.budget) (paid : sourceGrade (F.embed C) + 3 ≤ N)
    (ready : Prepared s (frame w v C t kind code data))
    (gate : test (page N s x) L (frame w v C t kind code data) [] = true) :
    ∃ u, draw N s x 2 = some u ∧ run N (seed N) (moves ++ [.draw x 2]) = some u ∧
      u.now.budget = s.now.budget-1 ∧ u.now.pointer = s.now.pointer ∧
      Valid N test L u (answer u w v C t) (denial N s x (frame w v C t kind code data) []) := by
  obtain ⟨u,step,play,budget,pointer,slots⟩ :=
    choose_correct (xs := []) (check := test) (L := L) ok base room
      (Nat.le_of_lt (credit t paid)) ready (by simp [Holds]) gate
  refine ⟨u,?_,play,budget,pointer,?_⟩
  · simp only [choose,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,drawn,rfl,_⟩ := step
    exact drawn
  · rw [← expected u w v C t kind code data]
    exact slots _ (List.mem_cons_self ..)

theorem keep {kind : EntryKind} {code : Nat} {data : List Nat} (h : Valid N test L s (answer s w v C t) e)
    (fit : Prepared s (frame w v C t kind code data))
    (sa : s.now.Saturated) (sb : u.now.Saturated)
    (pass : ∀ g, Passage s u id g) :
    Valid N test L u (answer u w v C t) (e.send id) := by
  rw [← expected s w v C t kind code data] at h
  rw [← expected u w v C t kind code data]
  have out := h.transport (pass _) sa sb (Extends.refl L) (Nat.le_refl _)
  simp only [Body.send,Frame.expected,Function.id_comp] at out ⊢
  rw [send_onBoard (pass 0).toGraded sa sb _ _ _ fit.bound] at out
  exact out

theorem insertValue (hi : w.rep i < s.now.dots.length) (hv : v < s.now.dots.length)
    (hb : w.rep b < s.now.dots.length)
    (lo : s.now.below (w.rep i) v = true) (up : s.now.below v (w.rep b) = true)
    (left : Valid N test L s (answer s w v C .left) l)
    (right : Valid N test L s (answer s w v C .right) r) :
    Valid N test L s (onBoard s.now w.rep w.nums (insertAt i b C))
      (.witness v (.pair .atom (.pair .atom (.pair l r)))) := by
  rw [insert_eq]
  apply Valid.ex hv
  rw [actual_ex (key s.now.dots.length s.now.graph.same ∘ w.rep) w.nums _ rfl]
  exact .conj (.path hi hv lo) (.conj (.path hv hb up) (.conj left right))

theorem collectValue (hv : v < s.now.dots.length)
    (arg : Valid N test L s (answer s w v C (.collectAt a)) e) :
    Valid N test L s (onBoard s.now w.rep w.nums (collect a C)) (.witness v e) := by
  rw [collect_eq]
  apply Valid.ex hv
  rw [actual_ex (key s.now.dots.length s.now.graph.same ∘ w.rep) w.nums _ rfl]
  exact arg

end TimeTravelZF.Aux.Replay.Trigger
