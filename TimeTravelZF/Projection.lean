import Std

/-!
# Projecting annotated histories to the game tree

Fix the budget and proof parameters. The structural checker lists every auxiliary atomic
query in its annotation, including queries in saved data. An instruction may copy old
queries and introduce those supplied by one numerical clause. The clause witnesses and
the next annotation can both depend on the current annotation.

This module proves the implication from those local conditions and one maximality
instance. It leaves the game checker, its arithmetic coding and the proof of its local
conditions to the application.
-/

set_option autoImplicit false

namespace TimeTravelZF

/-- A proper extension appends a nonempty block of moves. -/
def Proper {Move : Type} (h k : List Move) : Prop :=
  ∃ b, b ≠ [] ∧ k = h ++ b

/-- The history maximality principle for one specified predicate with fixed parameters. -/
def MaximalityAt {Move : Type} (legal D : List Move → Prop) : Prop :=
  (∃ h, legal h ∧ D h) →
    ∃ h, legal h ∧ D h ∧ ∀ k, legal k → Proper h k → ¬ D k

namespace Projection

/-- Ordinary numerical tests and the auxiliary atoms of one conjunction. -/
structure Tests (Query : Type) where
  ordinary : Bool
  queries : List Query

/-- A numerical clause evaluated at an assignment. Each output also takes a disjunct
index and a tuple of witnesses. Arity checks can be included in the ordinary tests. -/
structure Clause (Query : Type) where
  input : List Nat → Tests Query
  count : Nat
  output : List Nat → Nat → List Nat → Tests Query

variable {Move Annotation Query : Type} {O : Query → Prop}

/-- All ordinary and auxiliary atoms hold. No decidability of the interpretation is required. -/
def Tests.Holds (t : Tests Query) (O : Query → Prop) : Prop :=
  t.ordinary = true ∧ ∀ q ∈ t.queries, O q

/-- Truth of one universally closed numerical clause. -/
def Clause.Valid (c : Clause Query) (O : Query → Prop) : Prop :=
  ∀ a, (c.input a).Holds O → ∃ j, j < c.count ∧ ∃ w, (c.output a j w).Holds O

/-- A valid clause with no disjuncts rules out every assignment passing the input tests. -/
theorem Clause.no_input {c : Clause Query} (valid : c.Valid O) (empty : c.count = 0)
    (a : List Nat) : ¬ (c.input a).Holds O := by
  intro hin
  obtain ⟨j, hj, _⟩ := valid a hin
  rw [empty] at hj
  exact Nat.not_lt_zero j hj

/-- Data for a single proof and budget. The finite tests are independent of the interpretation. -/
structure Checker (Move Annotation Query : Type) where
  legal : List Move → Prop
  check : List Move → Annotation → Bool
  queries : List Move → Annotation → List Query
  clauses : List (Clause Query)

namespace Checker

/-- A history admits some checked annotation whose auxiliary queries are all true. -/
def Projected (C : Checker Move Annotation Query) (O : Query → Prop) (h : List Move) : Prop :=
  ∃ z, C.check h z = true ∧ ∀ q ∈ C.queries h z, O q

/-- With arithmetic codes for the inputs, projection adds an existential number quantifier
and a bounded scan of the query list. -/
theorem projected_iff_indices (C : Checker Move Annotation Query) (O : Query → Prop)
    (h : List Move) :
    C.Projected O h ↔ ∃ z, C.check h z = true ∧
      ∀ i : Nat, ∀ hi : i < (C.queries h z).length, O ((C.queries h z)[i]'hi) := by
  constructor
  · rintro ⟨z, hz, hall⟩
    exact ⟨z, hz, fun i hi ↦ hall _ (List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)⟩
  · rintro ⟨z, hz, hall⟩
    refine ⟨z, hz, ?_⟩
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    exact hall i hi

/-- Only the moves must extend. The next annotation may discard, duplicate or reorder
queries taken from the old annotation and the selected clause output. -/
def Advances (C : Checker Move Annotation Query) (h : List Move) (z : Annotation)
    (added : List Query) : Prop :=
  ∃ k z', C.legal k ∧ Proper h k ∧ C.check k z' = true ∧
    C.queries k z' ⊆ C.queries h z ++ added

/-- A structural step either needs no clause or presents an assignment whose input
queries are already available. It must handle every output passing the ordinary tests. -/
def Progress (C : Checker Move Annotation Query) : Prop :=
  ∀ h z, C.legal h → C.check h z = true →
    C.Advances h z [] ∨
    ∃ c ∈ C.clauses, ∃ a, (c.input a).ordinary = true ∧
      (c.input a).queries ⊆ C.queries h z ∧
      ∀ j, j < c.count → ∀ w, (c.output a j w).ordinary = true →
        C.Advances h z (c.output a j w).queries

variable {C : Checker Move Annotation Query}

/-- Every projected legal history has a proper projected legal extension. -/
theorem extend (progress : C.Progress) (truth : ∀ c ∈ C.clauses, c.Valid O)
    {h : List Move} (legal : C.legal h) (accepted : C.Projected O h) :
    ∃ k, C.legal k ∧ Proper h k ∧ C.Projected O k := by
  obtain ⟨z, hz, old⟩ := accepted
  have step : ∃ added, C.Advances h z added ∧ ∀ q ∈ added, O q := by
    rcases progress h z legal hz with free | ⟨c, hc, a, ordinary, used, resume⟩
    · exact ⟨[], free, by simp⟩
    · have input : (c.input a).Holds O := ⟨ordinary, fun q hq ↦ old q (used hq)⟩
      obtain ⟨j, hj, w, ok, fresh⟩ := truth c hc a input
      exact ⟨_, resume j hj w ok, fresh⟩
  obtain ⟨added, ⟨k, z', hk, proper, checked, copied⟩, fresh⟩ := step
  refine ⟨k, hk, proper, z', checked, ?_⟩
  intro q hq
  exact (List.mem_append.mp (copied hq)).elim (old q) (fresh q)

/-- One maximality instance excludes even a single accepted legal history. -/
theorem refute (progress : C.Progress) (truth : ∀ c ∈ C.clauses, c.Valid O)
    (maximal : MaximalityAt C.legal (C.Projected O)) :
    ¬ ∃ h, C.legal h ∧ C.Projected O h := by
  intro start
  obtain ⟨h, legal, accepted, last⟩ := maximal start
  obtain ⟨k, hk, proper, next⟩ := extend progress truth legal accepted
  exact last k hk proper next

end Checker
end Projection
end TimeTravelZF
