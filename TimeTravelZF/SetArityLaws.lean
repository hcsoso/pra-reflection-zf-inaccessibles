import TimeTravelZF.SetCodes
import TimeTravelZF.ArityLaws

/-!
# Free-variable bounds on arbitrary codes of ZF formulas

The value zero marks a decoding failure. Valid formulas have value one more than
their free-variable bound. Equality and membership store raw variable indices, so
every payload is legitimate for these constructors, including zero.
-/

set_option autoImplicit false

namespace TimeTravelZF.ZF.Arity

open Coding
open Signed.Arity (join bind)

def f (e : Nat) : Nat :=
  match Formula.decode e with
  | none => 0
  | some A => A.freeBound + 1

@[simp] theorem f_code (A : Formula) : f A.code = A.freeBound + 1 := by
  simp [f]

theorem f_zero : f 0 = 0 := by
  cases h : Formula.decode 0 with
  | none => simp [f, h]
  | some A =>
    have e := Formula.decode_some.mp h
    cases A <;> exact (node_ne_nil _ _ e).elim

theorem f_pos {e : Nat} : 0 < f e ↔ ∃ A : Formula, A.code = e := by
  constructor
  · intro h
    cases d : Formula.decode e with
    | none => simp [f, d] at h
    | some A => exact ⟨A, Formula.decode_some.mp d⟩
  · rintro ⟨A, rfl⟩
    rw [f_code]
    exact Nat.succ_pos _

theorem f_iff (n e : Nat) :
    (0 < f e ∧ f e ≤ n + 1) ↔ ∃ A : Formula, A.code = e ∧ Formula.Scoped n A := by
  constructor
  · rintro ⟨ok, small⟩
    obtain ⟨A, rfl⟩ := f_pos.mp ok
    rw [f_code] at small
    exact ⟨A, rfl, Nat.le_of_succ_le_succ small⟩
  · rintro ⟨A, rfl, scope⟩
    rw [f_code]
    exact ⟨Nat.succ_pos _, Nat.succ_le_succ scope⟩

private theorem node_inj {i j x y : Nat} (h : node i x = node j y) :
    i = j ∧ x = y := by
  have e : pair i x = pair j y := Nat.succ.inj h
  simpa using congrArg unpair e

private theorem join_succ (l r : Nat) : join (l + 1) (r + 1) = max l r + 1 := by
  simp [join] <;> omega

private theorem bind_succ (n : Nat) : bind (n + 1) = n - 1 + 1 := by
  unfold Signed.Arity.bind
  split <;> omega

private def rule (c p : Nat) : Nat :=
  match c with
  | 0 | 1 => max (unpair p).1 (unpair p).2 + 2
  | 2 => f p
  | 3 => join (f (unpair p).1) (f (unpair p).2)
  | 4 => bind (f p)
  | _ => 0

/-- A positive computed value reconstructs a canonical formula. This direction
prevents malformed inputs from acquiring a positive bound. -/
private theorem parent {c p : Nat} (h : 0 < rule c p) :
    ∃ A : Formula, A.code = node c p := by
  unfold rule at h
  split at h
  · exact ⟨.eq (unpair p).1 (unpair p).2, by rw [Formula.code, pair_unpair]⟩
  · exact ⟨.mem (unpair p).1 (unpair p).2, by rw [Formula.code, pair_unpair]⟩
  · obtain ⟨A, rfl⟩ := f_pos.mp h
    exact ⟨.neg A, rfl⟩
  · have both : 0 < f (unpair p).1 ∧ 0 < f (unpair p).2 := by
      unfold join at h
      split at h
      · omega
      · split at h <;> omega
    obtain ⟨A, ha⟩ := f_pos.mp both.1
    obtain ⟨B, hb⟩ := f_pos.mp both.2
    exact ⟨.conj A B, by rw [Formula.code, ha, hb, pair_unpair]⟩
  · have hp : 0 < f p := by unfold Signed.Arity.bind at h; split at h <;> omega
    obtain ⟨A, rfl⟩ := f_pos.mp hp
    exact ⟨.ex A, rfl⟩
  · omega

private theorem f_rule (c p : Nat) : f (node c p) = rule c p := by
  cases h : Formula.decode (node c p) with
  | none =>
    have z : rule c p = 0 := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨A, ha⟩ := parent (Nat.pos_of_ne_zero ne)
      cases (h.symm.trans (Formula.decode_some.mpr ha))
    simp [f, h, z]
  | some A =>
    rw [← Formula.decode_some.mp h, f_code]
    have e := Formula.decode_some.mp h
    cases A <;> simp only [Formula.code] at e <;>
      obtain ⟨rfl, rfl⟩ := node_inj e <;>
      simp [rule, Formula.freeBound, join_succ, bind_succ]

/-- The five branches are equality, membership, negation, conjunction and existential
quantification. All larger tags give zero. -/
theorem f_node (c p : Nat) :
    f (node c p) = [max (unpair p).1 (unpair p).2 + 2, max (unpair p).1 (unpair p).2 + 2,
      f p, join (f (unpair p).1) (f (unpair p).2), bind (f p)].getD c 0 := by
  rw [f_rule]
  match c with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | k + 5 => simp [rule, List.getD]

end TimeTravelZF.ZF.Arity
