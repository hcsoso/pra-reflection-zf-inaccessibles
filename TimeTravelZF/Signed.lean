import TimeTravelZF.Projection

/-!
# Signed numerical clauses for a fixed arithmetic conclusion

Each subformula occurrence contributes two clauses. The index of a predicate consists of
the occurrence's path and a sign. As arguments we keep the whole finite assignment, allowing
unused coordinates. An existential quantifier adds a new coordinate at the front.

`entails` proves the two implications from the clauses for any interpretation. The concrete
interpretation `canonical A` looks up occurrences only in the chosen formula `A`.
`canonical_valid` supplies the clause truth hypothesis of the projection argument.
These are semantic results in Lean. Verification of a generator of first-order proof codes
in primitive recursive arithmetic is a separate obligation.
-/

set_option autoImplicit false

namespace TimeTravelZF.Signed

open Projection

/-- Variables use de Bruijn indices. Index zero denotes the most recently bound variable. -/
inductive Term where
  | var (i : Nat)
  | zero
  | succ (a : Term)
  | add (a b : Term)
  | mul (a b : Term)

/-- Free variables past the supplied assignment default to zero. -/
def Term.eval (ρ : List Nat) : Term → Nat
  | .var i => ρ.getD i 0
  | .zero => 0
  | .succ a => a.eval ρ + 1
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

inductive Atom where
  | eq (a b : Term)
  | lt (a b : Term)

def Atom.test : Atom → List Nat → Bool
  | .eq a b, ρ => decide (a.eval ρ = b.eval ρ)
  | .lt a b, ρ => decide (a.eval ρ < b.eval ρ)

inductive Formula where
  | atom (d : Atom)
  | neg (b : Formula)
  | conj (b c : Formula)
  | ex (b : Formula)

def Formula.Holds : Formula → List Nat → Prop
  | .atom d, ρ => d.test ρ = true
  | .neg b, ρ => ¬ b.Holds ρ
  | .conj b c, ρ => b.Holds ρ ∧ c.Holds ρ
  | .ex b, ρ => ∃ x, b.Holds (x :: ρ)

/-- Paths are stored in reverse order. The first or only child uses `false`. -/
abbrev Path := List Bool

private def child (side : Bool) : Formula → Option Formula
  | .atom _ => none
  | .neg b | .ex b => if side then none else some b
  | .conj b c => some (if side then c else b)

def lookup (a : Formula) : Path → Option Formula
  | [] => some a
  | side :: p => (lookup a p).bind (child side)

structure Query where
  path : Path
  positive : Bool
  assignment : List Nat

def pos (p : Path) (ρ : List Nat) : Query := ⟨p, true, ρ⟩
def neg (p : Path) (ρ : List Nat) : Query := ⟨p, false, ρ⟩

/-- Invalid paths give no evidence. The formula to interpret is fixed before any query. -/
def canonical (a : Formula) (q : Query) : Prop :=
  ∃ b, lookup a q.path = some b ∧
    if q.positive then b.Holds q.assignment else ¬ b.Holds q.assignment

theorem canonical_pos {a b : Formula} {p : Path} (atNode : lookup a p = some b)
    (ρ : List Nat) : canonical a (pos p ρ) ↔ b.Holds ρ := by
  simp [canonical, pos, atNode]

theorem canonical_neg {a b : Formula} {p : Path} (atNode : lookup a p = some b)
    (ρ : List Nat) : canonical a (neg p ρ) ↔ ¬ b.Holds ρ := by
  simp [canonical, neg, atNode]

private abbrev Predicate := List Nat → Query

private def ask (q : Query) : Tests Query := ⟨true, [q]⟩

private def one (s : Predicate) (out : List Nat → Tests Query) : Clause Query :=
  ⟨fun ρ ↦ ask (s ρ), 1, fun ρ _ _ ↦ out ρ⟩

private def forbid (s : Predicate) (d : Atom) : Clause Query :=
  ⟨fun ρ ↦ ⟨d.test ρ, [s ρ]⟩, 0, fun _ _ _ ↦ ⟨false, []⟩⟩

private def eitherChild (s u v : Predicate) : Clause Query :=
  ⟨fun ρ ↦ ask (s ρ), 2, fun ρ j _ ↦ ask (if j = 0 then u ρ else v ρ)⟩

private def someChild (s u : Predicate) : Clause Query :=
  ⟨fun ρ ↦ ask (s ρ), 1, fun ρ _ w ↦ ask (u (w.headD 0 :: ρ))⟩

-- The universally quantified variable is supplied in the assignment, ahead of the parent tuple.
private def everyChild (s u : Predicate) : Clause Query :=
  one (fun a ↦ s a.tail) (fun a ↦ ask (u (a.headD 0 :: a.tail)))

/-- The clauses at a node precede the clauses of its children. The empty path is the root. -/
def clauses : Formula → Path → List (Clause Query)
  | .atom d, p =>
    [one (pos p) (fun ρ ↦ ⟨d.test ρ, []⟩), forbid (neg p) d]
  | .neg b, p =>
    one (pos p) (fun ρ ↦ ask (neg (false :: p) ρ)) ::
    one (neg p) (fun ρ ↦ ask (pos (false :: p) ρ)) ::
    clauses b (false :: p)
  | .conj b c, p =>
    one (pos p) (fun ρ ↦ ⟨true, [pos (false :: p) ρ, pos (true :: p) ρ]⟩) ::
    eitherChild (neg p) (neg (false :: p)) (neg (true :: p)) ::
    (clauses b (false :: p) ++ clauses c (true :: p))
  | .ex b, p =>
    someChild (pos p) (pos (false :: p)) ::
    everyChild (neg p) (neg (false :: p)) ::
    clauses b (false :: p)

variable {O : Query → Prop}

private theorem ask_iff {q : Query} : (ask q).Holds O ↔ O q := by
  simp [ask, Tests.Holds]

private theorem one_iff {s : Predicate} {out : List Nat → Tests Query} :
    (one s out).Valid O ↔ ∀ ρ, O (s ρ) → (out ρ).Holds O := by
  constructor
  · intro ok ρ h
    obtain ⟨_, _, _, passed⟩ := ok ρ (ask_iff.mpr h)
    exact passed
  · exact fun ok ρ h ↦ ⟨0, Nat.zero_lt_succ _, [], ok ρ (ask_iff.mp h)⟩

private theorem forbid_iff {s : Predicate} {d : Atom} :
    (forbid s d).Valid O ↔ ∀ ρ, O (s ρ) → ¬ d.test ρ = true := by
  constructor
  · intro ok ρ h ht
    exact Clause.no_input (c := forbid s d) ok rfl ρ ⟨ht, (ask_iff.mpr h).2⟩
  · intro ok ρ h
    exact (ok ρ (ask_iff.mp ⟨rfl, h.2⟩) h.1).elim

private theorem either_iff {s u v : Predicate} :
    (eitherChild s u v).Valid O ↔ ∀ ρ, O (s ρ) → O (u ρ) ∨ O (v ρ) := by
  constructor
  · intro ok ρ h
    obtain ⟨j, _, _, passed⟩ := ok ρ (ask_iff.mpr h)
    cases j with
    | zero => exact .inl (ask_iff.mp passed)
    | succ _ => exact .inr (ask_iff.mp passed)
  · intro ok ρ h
    rcases ok ρ (ask_iff.mp h) with hu | hv
    · exact ⟨0, Nat.zero_lt_succ 1, [], ask_iff.mpr hu⟩
    · exact ⟨1, Nat.lt_succ_self 1, [], ask_iff.mpr hv⟩

private theorem some_iff {s u : Predicate} :
    (someChild s u).Valid O ↔ ∀ ρ, O (s ρ) → ∃ x, O (u (x :: ρ)) := by
  constructor
  · intro ok ρ h
    obtain ⟨_, _, w, passed⟩ := ok ρ (ask_iff.mpr h)
    exact ⟨w.headD 0, ask_iff.mp passed⟩
  · intro ok ρ h
    obtain ⟨x, hx⟩ := ok ρ (ask_iff.mp h)
    exact ⟨0, Nat.zero_lt_succ 0, [x], ask_iff.mpr hx⟩

private theorem every_iff {s u : Predicate} :
    (everyChild s u).Valid O ↔ ∀ ρ, O (s ρ) → ∀ x, O (u (x :: ρ)) := by
  unfold everyChild
  rw [one_iff]
  constructor
  · exact fun ok ρ h x ↦ ask_iff.mp (ok (x :: ρ) h)
  · exact fun ok a h ↦ ask_iff.mpr (ok a.tail h (a.headD 0))

private theorem append_iff {l r : List (Clause Query)} :
    (∀ c ∈ l ++ r, c.Valid O) ↔ (∀ c ∈ l, c.Valid O) ∧ (∀ c ∈ r, c.Valid O) := by
  constructor
  · exact fun h ↦ ⟨fun c hc ↦ h c (List.mem_append_left r hc),
      fun c hc ↦ h c (List.mem_append_right l hc)⟩
  · exact fun h c hc ↦ (List.mem_append.mp hc).elim (h.1 c) (h.2 c)

private theorem atom_iff {d : Atom} {p : Path} :
    (∀ c ∈ clauses (.atom d) p, c.Valid O) ↔
      (∀ ρ, O (pos p ρ) → d.test ρ = true) ∧ (∀ ρ, O (neg p ρ) → ¬ d.test ρ = true) := by
  simp only [clauses, List.forall_mem_cons, one_iff, forbid_iff]
  simp [Tests.Holds]

private theorem neg_iff {b : Formula} {p : Path} :
    (∀ c ∈ clauses (.neg b) p, c.Valid O) ↔
      (∀ ρ, O (pos p ρ) → O (neg (false :: p) ρ)) ∧
      (∀ ρ, O (neg p ρ) → O (pos (false :: p) ρ)) ∧
      (∀ c ∈ clauses b (false :: p), c.Valid O) := by
  simp only [clauses, List.forall_mem_cons, one_iff, ask_iff]

private theorem conj_iff {b d : Formula} {p : Path} :
    (∀ c ∈ clauses (.conj b d) p, c.Valid O) ↔
      (∀ ρ, O (pos p ρ) → O (pos (false :: p) ρ) ∧ O (pos (true :: p) ρ)) ∧
      (∀ ρ, O (neg p ρ) → O (neg (false :: p) ρ) ∨ O (neg (true :: p) ρ)) ∧
      (∀ c ∈ clauses b (false :: p), c.Valid O) ∧
      (∀ c ∈ clauses d (true :: p), c.Valid O) := by
  simp only [clauses, List.forall_mem_cons, one_iff, either_iff, append_iff]
  simp [Tests.Holds]

private theorem ex_iff {b : Formula} {p : Path} :
    (∀ c ∈ clauses (.ex b) p, c.Valid O) ↔
      (∀ ρ, O (pos p ρ) → ∃ x, O (pos (false :: p) (x :: ρ))) ∧
      (∀ ρ, O (neg p ρ) → ∀ x, O (neg (false :: p) (x :: ρ))) ∧
      (∀ c ∈ clauses b (false :: p), c.Valid O) := by
  simp only [clauses, List.forall_mem_cons, some_iff, every_iff]

/-- Both child-to-parent implications use only validity of the generated clauses. -/
theorem entails (b : Formula) (p : Path) (ok : ∀ c ∈ clauses b p, c.Valid O) (ρ : List Nat) :
    (O (pos p ρ) → b.Holds ρ) ∧ (O (neg p ρ) → ¬ b.Holds ρ) := by
  induction b generalizing p ρ with
  | atom d =>
    obtain ⟨yes, no⟩ := atom_iff.mp ok
    exact ⟨yes ρ, no ρ⟩
  | neg b ih =>
    obtain ⟨yes, no, childOk⟩ := neg_iff.mp ok
    obtain ⟨hp, hn⟩ := ih _ childOk ρ
    exact ⟨fun h ↦ hn (yes ρ h), fun h hb ↦ hb (hp (no ρ h))⟩
  | conj b d ib id =>
    obtain ⟨yes, no, left, right⟩ := conj_iff.mp ok
    obtain ⟨bp, bn⟩ := ib _ left ρ
    obtain ⟨dp, dn⟩ := id _ right ρ
    constructor
    · intro h
      obtain ⟨l, r⟩ := yes ρ h
      exact ⟨bp l, dp r⟩
    · intro h pair
      exact (no ρ h).elim (fun l ↦ bn l pair.1) (fun r ↦ dn r pair.2)
  | ex b ih =>
    obtain ⟨yes, no, childOk⟩ := ex_iff.mp ok
    constructor
    · intro h
      obtain ⟨x, hx⟩ := yes ρ h
      exact ⟨x, (ih _ childOk (x :: ρ)).1 hx⟩
    · rintro h ⟨x, hx⟩
      exact (ih _ childOk (x :: ρ)).2 (no ρ h x) hx

/-- The interpretation from the original formula validates every clause in each subtree. -/
theorem valid_at {a b : Formula} {p : Path} (atNode : lookup a p = some b) :
    ∀ c ∈ clauses b p, c.Valid (canonical a) := by
  induction b generalizing p with
  | atom d =>
    exact atom_iff.mpr ⟨fun ρ ↦ (canonical_pos atNode ρ).mp,
      fun ρ ↦ (canonical_neg atNode ρ).mp⟩
  | neg b ih =>
    have sub : lookup a (false :: p) = some b := by rw [lookup, atNode]; rfl
    refine neg_iff.mpr ⟨fun ρ h ↦ (canonical_neg sub ρ).mpr ((canonical_pos atNode ρ).mp h),
      ?_, ih sub⟩
    intro ρ h
    exact (canonical_pos sub ρ).mpr (Classical.byContradiction ((canonical_neg atNode ρ).mp h))
  | conj b d ib id =>
    have left : lookup a (false :: p) = some b := by rw [lookup, atNode]; rfl
    have right : lookup a (true :: p) = some d := by rw [lookup, atNode]; rfl
    refine conj_iff.mpr ⟨?_, ?_, ib left, id right⟩
    · intro ρ h
      have pair := (canonical_pos atNode ρ).mp h
      exact ⟨(canonical_pos left ρ).mpr pair.1, (canonical_pos right ρ).mpr pair.2⟩
    · intro ρ h
      by_cases hb : b.Holds ρ
      · exact .inr ((canonical_neg right ρ).mpr
          (fun hd ↦ (canonical_neg atNode ρ).mp h ⟨hb, hd⟩))
      · exact .inl ((canonical_neg left ρ).mpr hb)
  | ex b ih =>
    have sub : lookup a (false :: p) = some b := by rw [lookup, atNode]; rfl
    refine ex_iff.mpr ⟨?_, ?_, ih sub⟩
    · intro ρ h
      obtain ⟨x, hx⟩ := (canonical_pos atNode ρ).mp h
      exact ⟨x, (canonical_pos sub _).mpr hx⟩
    · intro ρ h x
      exact (canonical_neg sub _).mpr (fun hx ↦ (canonical_neg atNode ρ).mp h ⟨x, hx⟩)

theorem canonical_valid (a : Formula) : ∀ c ∈ clauses a [], c.Valid (canonical a) :=
  valid_at (p := []) (a := a) rfl

theorem initial_negative (a : Formula) (ρ : List Nat) :
    canonical a (neg [] ρ) ↔ ¬ a.Holds ρ :=
  canonical_neg (p := []) (a := a) rfl ρ

end TimeTravelZF.Signed
