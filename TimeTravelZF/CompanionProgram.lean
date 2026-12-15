import TimeTravelZF.ListPrograms

/-! Companion tests compare literal sets of slots. They must tolerate repeats
and different list orders. The original lists remain available for the
coordinatewise gluing on a subsequent trip. -/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program
open Coding Game Stopping

namespace Lists

private def hit : Program 3 :=
  ifLt (.proj 0) (.proj 2) (.proj 1)
    (ifLt (.proj 2) (.proj 0) (.proj 1) (constNat 3 1))

private theorem eval_hit (x y p : Nat) :
    hit.eval (three x y p) = if x = p then 1 else y := by
  simp only [hit, eval_ifLt, project, first₃, last₃, second₃, eval_constNat]
  split <;> split <;> first | omega | split <;> omega

/-- Search a list of codes for the second argument. -/
def member : Program 2 := fold (.zero 1) hit

theorem eval_member {α : Type} (f : α → Nat) (xs : List α) (p : Nat) :
    member.eval (two (listCode f xs) p) = 1 ↔ ∃ x ∈ xs, f x = p := by
  unfold member
  induction xs with
  | nil =>
    change (0 : Nat) = 1 ↔ _
    simp
  | cons x xs ih =>
    rw [listCode_cons, fold_cons, eval_hit]
    by_cases h : f x = p <;> simp [h, ih]

private def gate (q x : Program 3) : Program 3 :=
  ifLt q (constNat 3 1) (.zero 3) (ifLt q (constNat 3 2) x (.zero 3))

private theorem gate_iff (q x : Program 3) (ρ : Fin 3 → Nat) :
    (gate q x).eval ρ = 1 ↔ q.eval ρ = 1 ∧ x.eval ρ = 1 := by
  simp only [gate, eval_ifLt, eval_constNat, show (zero 3).eval ρ = 0 from rfl]
  split <;> first | omega | split <;> omega

def included : Program 2 :=
  fold (constNat 1 1) (gate (member.apply₂ (.proj 2) (.proj 0)) (.proj 1))

theorem eval_included (xs ys : List Nat) :
    included.eval (two (listCode id xs) (listCode id ys)) = 1 ↔ ∀ i ∈ xs, i ∈ ys := by
  unfold included
  induction xs with
  | nil => simp only [listCode_nil, fold_nil, eval_constNat]; simp
  | cons x xs ih =>
    rw [listCode_cons, fold_cons, gate_iff, app₂, project, project, project,
      last₃, first₃, second₃, eval_member, ih]
    simp

def sameSet : Program 2 :=
  let forward : Program 3 := included.apply₂ (.proj 0) (.proj 1)
  let back : Program 3 := included.apply₂ (.proj 1) (.proj 0)
  (gate forward back).apply₃ (.proj 0) (.proj 1) (.zero 2)

theorem eval_sameSet (xs ys : List Nat) :
    sameSet.eval (two (listCode id xs) (listCode id ys)) = 1 ↔ ∀ i, i ∈ xs ↔ i ∈ ys := by
  simp only [sameSet, app₃, gate_iff, app₂, project, first₂, last₂, first₃,
    second₃, eval_included]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).mp, fun i ↦ (h i).mpr⟩⟩

private def hist (d : Program 3) :=
  rightCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ d))

private theorem eval_hist (d : Program 3) (ρ : Fin 3 → Nat) (y : Dot)
    (h : d.eval ρ = y.code) : (hist d).eval ρ = listCode id y.hist := by
  simp only [hist, app₁, h, Dot.code, eval_rightCode, unpair_pair]

/-- Input order is the named slot, its dot, and the proposed companion. -/
def companionTest : Program 3 :=
  gate (leftCode.apply₁ (.proj 2))
    (sameSet.apply₂ (hist (.proj 2)) (nodeCode.apply₂ (.proj 0) (hist (.proj 1))))

theorem eval_companionTest (x : Nat) (key next : Dot) :
    companionTest.eval (three x key.code next.code) = 1 ↔ companion x key next = true := by
  let ρ := three x key.code next.code
  have roof : (leftCode.apply₁ (proj 2)).eval ρ = boolCode next.roof :=
    (eval_fields_pair _ _).1
  have keyHist := eval_hist (.proj 1) ρ key rfl
  have nextHist := eval_hist (.proj 2) ρ next rfl
  change companionTest.eval ρ = 1 ↔ _
  rw [companionTest, gate_iff, roof, app₂, nextHist, app₂, keyHist, project,
    show ρ 0 = x from rfl, eval_nodeCode, companion_iff]
  have eq : node x (listCode id key.hist) = listCode id (x :: key.hist) := rfl
  rw [eq, eval_sameSet]
  have flag : boolCode next.roof = 1 ↔ next.roof = true := by
    cases next.roof <;> decide
  simp only [flag, List.mem_cons, or_comm]

end Lists

theorem eval_below (b : Board) (i j : Nat) :
    Lists.member.eval (two (listCode edgeCode b.graph.down) (pair i j)) = 1 ↔
      b.below i j = true := by
  rw [Lists.eval_member, Board.below, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨x,y⟩, h, eq⟩
    have e : (x,y) = (i,j) := by simpa [edgeCode] using congrArg unpair eq
    exact e ▸ h
  · exact fun h ↦ ⟨_, h, rfl⟩

theorem eval_same (b : Board) (i j : Nat) :
    Lists.member.eval (two (listCode edgeCode b.graph.same) (pair i j)) = 1 ↔
      b.same i j = true := by
  rw [Lists.eval_member, Board.same, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨x,y⟩, h, eq⟩
    have e : (x,y) = (i,j) := by simpa [edgeCode] using congrArg unpair eq
    exact e ▸ h
  · exact fun h ↦ ⟨_, h, rfl⟩

end TimeTravelZF.Arithmetic.Program
