import TimeTravelZF.ArithmeticCodes

/-!
# Arity recurrences on arbitrary numerical inputs

Zero marks decoding failure. Otherwise we store the arity plus one, so that a valid
closed expression has value one. Exact recoding matters for the zero term, whose only
valid payload is zero. Each recurrence covers the failure cases as well as valid codes.
-/

set_option autoImplicit false

namespace TimeTravelZF.Signed.Arity

open Coding

def t (x : Nat) : Nat :=
  match Term.decode x with
  | none => 0
  | some u => u.arity + 1

def a (x : Nat) : Nat :=
  match Atom.decode x with
  | none => 0
  | some d => d.arity + 1

def f (x : Nat) : Nat :=
  match Formula.decode x with
  | none => 0
  | some b => b.arity + 1

def join (l r : Nat) : Nat := if l = 0 then 0 else if r = 0 then 0 else max l r

def bind (u : Nat) : Nat := if u < 2 then u else u - 1

@[simp] theorem t_code (u : Term) : t u.code = u.arity + 1 := by simp [t]
@[simp] theorem a_code (d : Atom) : a d.code = d.arity + 1 := by simp [a]
@[simp] theorem f_code (b : Formula) : f b.code = b.arity + 1 := by simp [f]

private theorem node_inj {i j x y : Nat} (h : node i x = node j y) :
    i = j ∧ x = y := by
  have e : pair i x = pair j y := Nat.succ.inj h
  simpa using congrArg unpair e

theorem t_zero : t 0 = 0 := by
  cases h : Term.decode 0 with
  | none => simp [t, h]
  | some u =>
    have e := Term.decode_some.mp h
    cases u <;> exact (node_ne_nil _ _ e).elim

theorem a_zero : a 0 = 0 := by
  cases h : Atom.decode 0 with
  | none => simp [a, h]
  | some d =>
    have e := Atom.decode_some.mp h
    cases d <;> exact (node_ne_nil _ _ e).elim

theorem f_zero : f 0 = 0 := by
  cases h : Formula.decode 0 with
  | none => simp [f, h]
  | some b =>
    have e := Formula.decode_some.mp h
    cases b <;> exact (node_ne_nil _ _ e).elim

private theorem term_of_pos {x : Nat} (h : 0 < t x) : ∃ u : Term, u.code = x := by
  cases d : Term.decode x with
  | none => simp [t, d] at h
  | some u => exact ⟨u, Term.decode_some.mp d⟩

private theorem atom_of_pos {x : Nat} (h : 0 < a x) : ∃ u : Atom, u.code = x := by
  cases d : Atom.decode x with
  | none => simp [a, d] at h
  | some u => exact ⟨u, Atom.decode_some.mp d⟩

private theorem formula_of_pos {x : Nat} (h : 0 < f x) : ∃ u : Formula, u.code = x := by
  cases d : Formula.decode x with
  | none => simp [f, d] at h
  | some u => exact ⟨u, Formula.decode_some.mp d⟩

private theorem join_pos {l r : Nat} (h : 0 < join l r) : 0 < l ∧ 0 < r := by
  unfold join at h
  split at h
  · omega
  · split at h <;> omega

private theorem term_pair {p : Nat} (h : 0 < join (t (unpair p).1) (t (unpair p).2)) :
    ∃ u v : Term, pair u.code v.code = p := by
  obtain ⟨hl, hr⟩ := join_pos h
  obtain ⟨u, hu⟩ := term_of_pos hl
  obtain ⟨v, hv⟩ := term_of_pos hr
  exact ⟨u, v, by rw [hu, hv, pair_unpair]⟩

private theorem formula_pair {p : Nat} (h : 0 < join (f (unpair p).1) (f (unpair p).2)) :
    ∃ u v : Formula, pair u.code v.code = p := by
  obtain ⟨hl, hr⟩ := join_pos h
  obtain ⟨u, hu⟩ := formula_of_pos hl
  obtain ⟨v, hv⟩ := formula_of_pos hr
  exact ⟨u, v, by rw [hu, hv, pair_unpair]⟩

private theorem join_succ (l r : Nat) : join (l + 1) (r + 1) = max l r + 1 := by
  simp [join] <;> omega

private theorem bind_succ (n : Nat) : bind (n + 1) = n - 1 + 1 := by
  unfold bind
  split <;> omega

private def termRule (tag p : Nat) : Nat :=
  match tag with
  | 0 => p + 2
  | 1 => if p = 0 then 1 else 0
  | 2 => t p
  | 3 | 4 => join (t (unpair p).1) (t (unpair p).2)
  | _ => 0

private theorem term_parent {tag p : Nat} (h : 0 < termRule tag p) :
    ∃ u : Term, u.code = node tag p := by
  unfold termRule at h
  split at h
  · exact ⟨.var p, rfl⟩
  · split at h
    · subst p
      exact ⟨.zero, rfl⟩
    · omega
  · obtain ⟨u, rfl⟩ := term_of_pos h
    exact ⟨.succ u, rfl⟩
  · obtain ⟨u, v, rfl⟩ := term_pair h
    exact ⟨.add u v, rfl⟩
  · obtain ⟨u, v, rfl⟩ := term_pair h
    exact ⟨.mul u v, rfl⟩
  · omega

theorem t_node (tag p : Nat) :
    t (node tag p) = match tag with
      | 0 => p + 2
      | 1 => if p = 0 then 1 else 0
      | 2 => t p
      | 3 | 4 => join (t (unpair p).1) (t (unpair p).2)
      | _ => 0 := by
  change t (node tag p) = termRule tag p
  cases h : Term.decode (node tag p) with
  | none =>
    have z : termRule tag p = 0 := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨u, hu⟩ := term_parent (Nat.pos_of_ne_zero ne)
      cases (h.symm.trans (Term.decode_some.mpr hu))
    simp [t, h, z]
  | some u =>
    rw [← Term.decode_some.mp h, t_code]
    have e := Term.decode_some.mp h
    cases u <;> simp only [Term.code] at e <;>
      obtain ⟨rfl, rfl⟩ := node_inj e <;> simp [termRule, Term.arity, join_succ]

private def atomRule (tag p : Nat) : Nat :=
  match tag with
  | 0 | 1 => join (t (unpair p).1) (t (unpair p).2)
  | _ => 0

private theorem atom_parent {tag p : Nat} (h : 0 < atomRule tag p) :
    ∃ d : Atom, d.code = node tag p := by
  unfold atomRule at h
  split at h
  · obtain ⟨u, v, rfl⟩ := term_pair h
    exact ⟨.eq u v, rfl⟩
  · obtain ⟨u, v, rfl⟩ := term_pair h
    exact ⟨.lt u v, rfl⟩
  · omega

theorem a_node (tag p : Nat) :
    a (node tag p) = match tag with
      | 0 | 1 => join (t (unpair p).1) (t (unpair p).2)
      | _ => 0 := by
  change a (node tag p) = atomRule tag p
  cases h : Atom.decode (node tag p) with
  | none =>
    have z : atomRule tag p = 0 := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨d, hd⟩ := atom_parent (Nat.pos_of_ne_zero ne)
      cases (h.symm.trans (Atom.decode_some.mpr hd))
    simp [a, h, z]
  | some d =>
    rw [← Atom.decode_some.mp h, a_code]
    have e := Atom.decode_some.mp h
    cases d <;> simp only [Atom.code] at e <;>
      obtain ⟨rfl, rfl⟩ := node_inj e <;> simp [atomRule, Atom.arity, join_succ]

private def formulaRule (tag p : Nat) : Nat :=
  match tag with
  | 0 => a p
  | 1 => f p
  | 2 => join (f (unpair p).1) (f (unpair p).2)
  | 3 => bind (f p)
  | _ => 0

private theorem formula_parent {tag p : Nat} (h : 0 < formulaRule tag p) :
    ∃ b : Formula, b.code = node tag p := by
  unfold formulaRule at h
  split at h
  · obtain ⟨d, rfl⟩ := atom_of_pos h
    exact ⟨.atom d, rfl⟩
  · obtain ⟨b, rfl⟩ := formula_of_pos h
    exact ⟨.neg b, rfl⟩
  · obtain ⟨b, c, rfl⟩ := formula_pair h
    exact ⟨.conj b c, rfl⟩
  · have hp : 0 < f p := by unfold bind at h; split at h <;> omega
    obtain ⟨b, rfl⟩ := formula_of_pos hp
    exact ⟨.ex b, rfl⟩
  · omega

theorem f_node (tag p : Nat) :
    f (node tag p) = match tag with
      | 0 => a p
      | 1 => f p
      | 2 => join (f (unpair p).1) (f (unpair p).2)
      | 3 => bind (f p)
      | _ => 0 := by
  change f (node tag p) = formulaRule tag p
  cases h : Formula.decode (node tag p) with
  | none =>
    have z : formulaRule tag p = 0 := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨b, hb⟩ := formula_parent (Nat.pos_of_ne_zero ne)
      cases (h.symm.trans (Formula.decode_some.mpr hb))
    simp [f, h, z]
  | some b =>
    rw [← Formula.decode_some.mp h, f_code]
    have e := Formula.decode_some.mp h
    cases b <;> simp only [Formula.code] at e <;>
      obtain ⟨rfl, rfl⟩ := node_inj e <;> simp [formulaRule, Formula.arity, join_succ, bind_succ]

theorem f_iff (n e : Nat) : (0 < f e ∧ f e ≤ n + 1) ↔ FormArithAt n e = true := by
  cases h : Formula.decode e <;> simp [f, FormArithAt, h]

end TimeTravelZF.Signed.Arity
