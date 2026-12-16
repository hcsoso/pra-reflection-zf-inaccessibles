import TimeTravelZF.BankSupply

/-! A valid denial at an axiom leaf already pays for the new choices.
This does not depend on the grades of any cut sites in the program. -/
set_option autoImplicit false
namespace TimeTravelZF.Game

def Capped (N : Nat) (b : Board) := ∀ d ∈ b.dots, d.credit ≤ N
def Caps (N : Nat) (s : State) := Capped N s.now ∧ ∀ b ∈ s.archive, Capped N b

variable {s u : State} {N : Nat}

theorem Caps.birth (h : Caps N s) (base : Option Nat) : Caps N (s.birth N base) := by
  constructor
  · intro d hd
    simp only [State.birth,List.mem_append,List.mem_singleton] at hd
    rcases hd with old | rfl
    · exact h.1 d old
    · exact Nat.le_refl _
  · intro b hb
    simp only [State.birth,List.mem_append,List.mem_singleton] at hb
    rcases hb with old | rfl
    · exact h.2 b old
    · exact h.1

theorem Caps.inserts (h : Caps N s) (k i : Nat) : Caps N (Game.inserts N k i s) := by
  induction k generalizing s i with
  | zero => exact h
  | succ k ih => exact ih (h.birth (some i)) _

theorem Caps.roofs (h : Caps N s) (k : Nat) : Caps N (Game.roofs N k s) := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih => exact ih (h.birth none)

theorem Caps.step (h : Caps N s) {m : Move} (ok : Game.step N s m = some u) :
    Caps N u := by
  cases m with
  | draw x k =>
    simp only [Game.step,draw,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨_,_,_,_,rfl⟩ := ok
    apply Caps.roofs
    apply Caps.inserts
    exact h
  | trip x z y t j =>
    obtain ⟨d,rfl⟩ := Regularity.travel_of_trip ok
    refine ⟨?_,h.2⟩
    intro e he
    simp only [Travel.out,paste,List.mem_append,List.mem_map] at he
    rcases he with old | ⟨v,hv,rfl⟩
    · exact h.2 _ (List.mem_of_getElem? d.page) _ old
    · exact Nat.le_trans (Nat.min_le_left _ _) (h.1 v hv)

theorem caps_run {moves : List Move} (ok : run N (seed N) moves = some u) : Caps N u := by
  have go {s : State} {ms : List Move} (h : Caps N s) (e : run N s ms = some u) :
      Caps N u := by
    induction ms generalizing s with
    | nil => cases e; exact h
    | cons _ _ ih =>
      obtain ⟨_,stepOk,rest⟩ := Option.bind_eq_some_iff.mp e
      exact ih (h.step stepOk) rest
  unfold seed at ok
  apply go _ ok
  apply Caps.birth
  apply Caps.birth
  exact ⟨by simp [Capped],by simp⟩

end TimeTravelZF.Game

namespace TimeTravelZF.Aux.Replay
open Game

variable {s : State} {N pc i b a : Nat} {moves : List Move} {P : List Site}
  {test : EntryTest} {L : Ledger} {w : Frame} {xs : Slots} {Γ : Ctx} {C : ZF.Formula}

theorem Valid.denialGrade {B : Body} {e : Evidence}
    (h : Valid N test L s (.neg B) e) (cap : Capped N s.now) : B.grade + 1 ≤ N := by
  cases h with
  | ret p _ _ credits _ _ =>
    rw [Frame.grade]
    exact Nat.le_trans credits (cap _ (List.mem_of_getElem? p.travel.keyAt))

theorem Active.denialGrade {A : F} {t : Tree} (h : Active P test N L s t Γ w xs pc)
    (ok : run N (seed N) moves = some s) (mem : A.neg ∈ Γ) : sourceGrade A + 1 ≤ N := by
  obtain ⟨e,_,valid⟩ := slotEvidence h.typed h.valid mem
  have bound := Valid.denialGrade (B := onBoard s.now w.rep w.nums A) valid (caps_run ok).1
  simpa only [onBoard,actual,grade_close] using bound

theorem grade_rename (A : F) (σ : Nat → Nat) :
    sourceGrade (A.rename σ) = sourceGrade A := by
  induction A generalizing σ <;> simp only [F.rename,sourceGrade, *]

theorem grade_substN (A : F) (σ : Nat → Num) :
    sourceGrade (A.substN σ) = sourceGrade A := by
  induction A generalizing σ <;> simp only [F.substN,sourceGrade, *]

theorem grade_insert (i b : Nat) (C : ZF.Formula) :
    sourceGrade (insertAt i b C) = sourceGrade (F.embed C) + 2 := by
  simp only [insertAt,failures,sourceGrade,grade_rename]
  omega

theorem grade_collect (a : Nat) (C : ZF.Formula) :
    sourceGrade (collect a C) = sourceGrade (F.embed C) + 2 := by
  simp only [collect,Relation.atPair,← F.embed_rename,sourceGrade,grade_rename]
  omega

theorem Active.insertCredit (h : Active P test N L s (.insertFailures i b C) Γ w xs pc)
    (ok : run N (seed N) moves = some s) : sourceGrade (F.embed C) + 3 ≤ N := by
  have check := h.checked
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at check
  simpa only [grade_insert] using h.denialGrade ok check.2

theorem Active.collectCredit (h : Active P test N L s (.collection a C) Γ w xs pc)
    (ok : run N (seed N) moves = some s) : sourceGrade (F.embed C) + 3 ≤ N := by
  have check := h.checked
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at check
  simpa only [grade_collect] using h.denialGrade ok check.2

end TimeTravelZF.Aux.Replay
