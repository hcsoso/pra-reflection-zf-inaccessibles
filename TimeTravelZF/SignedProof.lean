import TimeTravelZF.Signed

/-!
# Finite deductions for the signed clauses

The one-sided rules of Section 4 refute a list of simultaneous assertions. A script contains
only rule instructions and finite syntax. The checker starts with the requested end sequent
and computes all premise sequents. Its only leaves are the supplied closing sequents.

A query takes the entire current tuple as in `Signed`. The expression `wk a` is an explicit
de Bruijn shift of the free variables of `a` by one. The checker tracks how many variables
have been introduced along a branch. Instantiation at a fresh variable requires positive
depth, even when the root assignment was empty.
-/

set_option autoImplicit false

namespace TimeTravelZF.Signed

deriving instance DecidableEq for Term
deriving instance DecidableEq for Atom

namespace Deduction

inductive Expr where
  | atom (a : Atom)
  | tag (p : Path) (s : Bool)
  | neg (a : Expr)
  | conj (a b : Expr)
  | ex (a : Expr)
  | wk (a : Expr)
  deriving DecidableEq

open Expr

abbrev Sequent := List Expr

/-- The number on each closing sequent is its minimum assignment length. -/
abbrev Theory := List (Nat × Sequent)

def embed : Formula → Expr
  | .atom d => .atom d
  | .neg b => .neg (embed b)
  | .conj b c => .conj (embed b) (embed c)
  | .ex b => .ex (embed b)

/-- Section 8, lines 559–561. The last clause uses the new variable in the child only. -/
def axioms : Formula → Path → Theory
  | .atom d, p => [(0, [Expr.neg (atom d), tag p true]), (0, [atom d, tag p false])]
  | .neg b, p =>
    (0, [Expr.neg (tag (false :: p) false), tag p true]) ::
    (0, [Expr.neg (tag (false :: p) true), tag p false]) :: axioms b (false :: p)
  | .conj b c, p =>
    (0, [Expr.neg (conj (tag (false :: p) true) (tag (true :: p) true)), tag p true]) ::
    (0, [Expr.neg (tag (true :: p) false), Expr.neg (tag (false :: p) false), tag p false]) ::
    (axioms b (false :: p) ++ axioms c (true :: p))
  | .ex b, p =>
    (0, [Expr.neg (ex (tag (false :: p) true)), tag p true]) ::
    (1, [Expr.neg (tag (false :: p) false), wk (tag p false)]) :: axioms b (false :: p)

/-- `keep` implements exchange, contraction and discarding. The two quantifier instructions
open a positive existential with a fresh variable and instantiate a shifted denial at index 0. -/
inductive Script where
  | close (minDepth : Nat)
  | keep (premise : Sequent) (d : Script)
  | cut (a : Expr) (l r : Script)
  | pair (d : Script)
  | splitPair (l r : Script)
  | double (d : Script)
  | openEx (d : Script)
  | inst (d : Script)

/-- Check a deduction by structural recursion without evaluating any numerical predicate. -/
def check (Δ : Theory) (n : Nat) (Γ : Sequent) : Script → Bool
  | .close k => decide (k ≤ n) && decide ((k, Γ) ∈ Δ)
  | .keep Ξ d => Ξ.all (fun e ↦ decide (e ∈ Γ)) && check Δ n Ξ d
  | .cut a l r => check Δ n (a :: Γ) l && check Δ n (Expr.neg a :: Γ) r
  | .pair d => match Γ with
    | .conj a b :: tail => check Δ n (a :: b :: tail) d
    | _ => false
  | .splitPair l r => match Γ with
    | .neg (.conj a b) :: tail =>
      check Δ n (Expr.neg a :: tail) l && check Δ n (Expr.neg b :: tail) r
    | _ => false
  | .double d => match Γ with
    | .neg (.neg a) :: tail => check Δ n (a :: tail) d
    | _ => false
  | .openEx d => match Γ with
    | .ex a :: tail => check Δ (n + 1) (a :: tail.map wk) d
    | _ => false
  | .inst d => match Γ, n with
    | .wk (.neg (.ex a)) :: tail, k + 1 => check Δ (k + 1) (Expr.neg a :: tail) d
    | _, _ => false

/-- The negative target uses the original assertion. One more double-negation rule
converts its refutation to the implication with a negated consequent. -/
def target (b : Formula) (p : Path) (s : Bool) : Sequent :=
  [if s then Expr.neg (embed b) else embed b, tag p s]

/-- Generate the two child-to-parent deductions. -/
def generate : Formula → Path → Bool → Script
  | .atom _, _, _ => .close 0
  | .neg b, p, true =>
    .double (.cut (tag (false :: p) false)
      (.keep (target b (false :: p) false) (generate b (false :: p) false))
      (.keep [Expr.neg (tag (false :: p) false), tag p true] (.close 0)))
  | .neg b, p, false =>
    .cut (tag (false :: p) true)
      (.keep (target b (false :: p) true) (generate b (false :: p) true))
      (.keep [Expr.neg (tag (false :: p) true), tag p false] (.close 0))
  | .conj b c, p, true =>
    .cut (conj (tag (false :: p) true) (tag (true :: p) true))
      (.pair (.keep
        [Expr.neg (conj (embed b) (embed c)), tag (false :: p) true, tag (true :: p) true]
        (.splitPair
          (.keep (target b (false :: p) true) (generate b (false :: p) true))
          (.keep (target c (true :: p) true) (generate c (true :: p) true)))))
      (.keep [Expr.neg (conj (tag (false :: p) true) (tag (true :: p) true)), tag p true]
        (.close 0))
  | .conj b c, p, false =>
    .pair (.cut (tag (false :: p) false)
      (.keep (target b (false :: p) false) (generate b (false :: p) false))
      (.cut (tag (true :: p) false)
        (.keep (target c (true :: p) false) (generate c (true :: p) false))
        (.keep [Expr.neg (tag (true :: p) false), Expr.neg (tag (false :: p) false), tag p false]
          (.close 0))))
  | .ex b, p, true =>
    .cut (ex (tag (false :: p) true))
      (.openEx (.keep [wk (Expr.neg (ex (embed b))), tag (false :: p) true]
        (.inst (generate b (false :: p) true))))
      (.keep [Expr.neg (ex (tag (false :: p) true)), tag p true] (.close 0))
  | .ex b, p, false =>
    .openEx (.cut (tag (false :: p) false)
      (.keep (target b (false :: p) false) (generate b (false :: p) false))
      (.keep [Expr.neg (tag (false :: p) false), wk (tag p false)] (.close 1)))

theorem generated (b : Formula) (p : Path) (s : Bool) (Δ : Theory) (n : Nat)
    (h : axioms b p ⊆ Δ) :
    check Δ n (target b p s) (generate b p s) = true := by
  induction b generalizing p s n with
  | atom d =>
    simp only [axioms, List.cons_subset] at h
    cases s <;> simp [generate, target, embed, check, h.1, h.2.1]
  | neg b ih =>
    simp only [axioms, List.cons_subset] at h
    have sub := ih (false :: p) (!s) n h.2.2
    cases s <;> simp [generate, target, embed, check, h.1, h.2.1] at sub ⊢ <;> exact sub
  | conj b c ib ic =>
    simp only [axioms, List.cons_subset] at h
    have left := ib (false :: p) s n (fun _ ha ↦ h.2.2 (List.mem_append_left _ ha))
    have right := ic (true :: p) s n (fun _ ha ↦ h.2.2 (List.mem_append_right _ ha))
    cases s <;> simp [generate, target, embed, check, h.1, h.2.1] at left right ⊢ <;>
      exact ⟨left, right⟩
  | ex b ih =>
    simp only [axioms, List.cons_subset] at h
    have sub := ih (false :: p) s (n + 1) h.2.2
    cases s <;> simp [generate, target, embed, check, h.1, h.2.1] at sub ⊢ <;> exact sub

/-- Both implications as refutations of the premise and the negated conclusion. -/
def implication (b : Formula) (p : Path) (s : Bool) : Script :=
  if s then generate b p true else .double (generate b p false)

theorem implication_checked (b : Formula) (p : Path) (s : Bool) :
    check (axioms b p) 0 [Expr.neg (if s then embed b else Expr.neg (embed b)), tag p s]
      (implication b p s) = true := by
  cases s
  · exact generated b p false _ _ (List.Subset.refl _)
  · exact generated b p true _ _ (List.Subset.refl _)

/-- Cut a proof of the arithmetic conclusion against the generated negative deduction.
The proof of the conclusion enters as a refutation of its denial. -/
def rootCut (b : Formula) (d : Script) : Script :=
  .cut (embed b) (generate b [] false) (.keep [Expr.neg (embed b)] d)

theorem rootCut_checked (b : Formula) (d : Script) (Δ : Theory)
    (sub : axioms b [] ⊆ Δ) (proof : check Δ 0 [Expr.neg (embed b)] d = true) :
    check Δ 0 [tag [] false] (rootCut b d) = true := by
  rw [rootCut, check, Bool.and_eq_true]
  exact ⟨generated b [] false Δ 0 sub, by simp [check, proof]⟩

/-- The finite part of the initial refutation with the translated proof left as a leaf.
This statement does not require the arithmetic conclusion to be true. -/
theorem rootCut_with_leaf (b : Formula) :
    check ((0, [Expr.neg (embed b)]) :: axioms b []) 0 [tag [] false]
      (rootCut b (.close 0)) = true :=
  rootCut_checked _ _ _ (fun _ ha ↦ .tail _ ha) (by simp [check])

def Holds (O : Query → Prop) (ρ : List Nat) : Expr → Prop
  | .atom d => d.test ρ = true
  | .tag p s => O ⟨p, s, ρ⟩
  | .neg a => ¬ Holds O ρ a
  | .conj a b => Holds O ρ a ∧ Holds O ρ b
  | .ex a => ∃ x, Holds O (x :: ρ) a
  | .wk a => Holds O ρ.tail a

def Refutes (O : Query → Prop) (n : Nat) (Γ : Sequent) : Prop :=
  ∀ ρ : List Nat, n ≤ ρ.length → (∀ a ∈ Γ, Holds O ρ a) → False

def Valid (O : Query → Prop) (Δ : Theory) : Prop :=
  ∀ kΓ ∈ Δ, Refutes O kΓ.1 kΓ.2

variable {O : Query → Prop} {Δ : Theory}

/-- Soundness for arbitrary scripts, without a hypothesis about the signed implications. -/
theorem sound (h : Valid O Δ) (d : Script) {n : Nat} {Γ : Sequent}
    (ok : check Δ n Γ d = true) : Refutes O n Γ := by
  induction d generalizing n Γ with
  | close k =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact fun ρ hρ ↦ h (k, Γ) ok.2 ρ (Nat.le_trans ok.1 hρ)
  | keep Ξ d ih =>
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    exact fun ρ hρ hs ↦ ih ok.2 ρ hρ (fun a ha ↦ hs a (ok.1 a ha))
  | cut a l r il ir =>
    rw [check, Bool.and_eq_true] at ok
    intro ρ hρ hs
    by_cases yes : Holds O ρ a
    · exact il ok.1 ρ hρ (List.forall_mem_cons.mpr ⟨yes, hs⟩)
    · exact ir ok.2 ρ hρ (List.forall_mem_cons.mpr ⟨yes, hs⟩)
  | pair d ih =>
    unfold check at ok
    split at ok <;> try contradiction
    intro ρ hρ hs
    apply ih ok ρ hρ
    simp only [List.forall_mem_cons, Holds] at hs ⊢
    exact ⟨hs.1.1, hs.1.2, hs.2⟩
  | splitPair l r il ir =>
    unfold check at ok
    split at ok <;> try contradiction
    rename_i a b tail
    rw [Bool.and_eq_true] at ok
    intro ρ hρ hs
    simp only [List.forall_mem_cons, Holds] at hs
    by_cases yes : Holds O ρ a
    · exact ir ok.2 ρ hρ (List.forall_mem_cons.mpr ⟨fun hb ↦ hs.1 ⟨yes, hb⟩, hs.2⟩)
    · exact il ok.1 ρ hρ (List.forall_mem_cons.mpr ⟨yes, hs.2⟩)
  | double d ih =>
    unfold check at ok
    split at ok <;> try contradiction
    intro ρ hρ hs
    simp only [List.forall_mem_cons, Holds] at hs
    exact hs.1 (fun ha ↦ ih ok ρ hρ (List.forall_mem_cons.mpr ⟨ha, hs.2⟩))
  | openEx d ih =>
    unfold check at ok
    split at ok <;> try contradiction
    intro ρ hρ hs
    simp only [List.forall_mem_cons, Holds] at hs
    obtain ⟨⟨x, hx⟩, tail⟩ := hs
    apply ih ok (x :: ρ) (Nat.succ_le_succ hρ)
    exact List.forall_mem_cons.mpr ⟨hx, fun a ha ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact tail b hb⟩
  | inst d ih =>
    unfold check at ok
    split at ok <;> try contradiction
    intro ρ hρ hs
    cases ρ with
    | nil => simp at hρ
    | cons x ρ =>
      simp only [List.forall_mem_cons, Holds, List.tail_cons] at hs
      exact ih ok (x :: ρ) hρ (List.forall_mem_cons.mpr ⟨fun ha ↦ hs.1 ⟨x, ha⟩, hs.2⟩)

private theorem singleton {q : Query} (h : O q) : ∀ r ∈ [q], O r :=
  List.forall_mem_cons.mpr ⟨h, by simp⟩

private theorem two {n : Nat} {a b : Expr}
    (h : ∀ ρ : List Nat, n ≤ ρ.length → Holds O ρ a → Holds O ρ b → False) :
    Refutes O n [a, b] := by
  intro ρ hn hs
  exact h ρ hn (hs a (.head _)) (hs b (.tail _ (.head _)))

/-- Each numerical clause supplies its own closing sequent. In the negative existential
case we must have a nonempty assignment to use the universal variable. -/
theorem valid_of_clauses (b : Formula) (p : Path)
    (ok : ∀ c ∈ clauses b p, c.Valid O) : Valid O (axioms b p) := by
  induction b generalizing p with
  | atom d =>
    simp only [clauses, List.forall_mem_cons] at ok
    simp only [Valid, axioms, List.forall_mem_cons]
    refine ⟨two ?_, two ?_, by simp⟩
    · intro ρ _ deny yes
      obtain ⟨_, _, _, out⟩ := ok.1 ρ ⟨rfl, singleton yes⟩
      exact deny out.1
    · intro ρ _ atomTrue no
      obtain ⟨j, hj, _⟩ := ok.2.1 ρ ⟨atomTrue, singleton no⟩
      exact Nat.not_lt_zero j hj
  | neg b ih =>
    simp only [clauses, List.forall_mem_cons] at ok
    simp only [Valid, axioms, List.forall_mem_cons]
    refine ⟨two ?_, two ?_, ih _ ok.2.2⟩
    · intro ρ _ deny yes
      obtain ⟨_, _, _, out⟩ := ok.1 ρ ⟨rfl, singleton yes⟩
      exact deny (out.2 _ (.head _))
    · intro ρ _ deny no
      obtain ⟨_, _, _, out⟩ := ok.2.1 ρ ⟨rfl, singleton no⟩
      exact deny (out.2 _ (.head _))
  | conj b c ib ic =>
    simp only [clauses, List.forall_mem_cons] at ok
    simp only [Valid, axioms, List.forall_mem_cons]
    refine ⟨two ?_, ?_, ?_⟩
    · intro ρ _ deny yes
      obtain ⟨_, _, _, out⟩ := ok.1 ρ ⟨rfl, singleton yes⟩
      exact deny ⟨out.2 _ (.head _), out.2 _ (.tail _ (.head _))⟩
    · intro ρ _ hs
      simp only [List.forall_mem_cons, Holds] at hs
      obtain ⟨j, _, _, out⟩ := ok.2.1 ρ ⟨rfl, singleton hs.2.2.1⟩
      cases j with
      | zero => exact hs.2.1 (out.2 _ (.head _))
      | succ _ => exact hs.1 (out.2 _ (.head _))
    · have left := ib (false :: p) (fun c hc ↦ ok.2.2 c (List.mem_append_left _ hc))
      have right := ic (true :: p) (fun c hc ↦ ok.2.2 c (List.mem_append_right _ hc))
      exact fun a ha ↦ (List.mem_append.mp ha).elim (left a) (right a)
  | ex b ih =>
    simp only [clauses, List.forall_mem_cons] at ok
    simp only [Valid, axioms, List.forall_mem_cons]
    refine ⟨two ?_, two ?_, ih _ ok.2.2⟩
    · intro ρ _ deny yes
      obtain ⟨_, _, w, out⟩ := ok.1 ρ ⟨rfl, singleton yes⟩
      exact deny ⟨w.headD 0, out.2 _ (.head _)⟩
    · intro ρ hn deny no
      cases ρ with
      | nil => simp at hn
      | cons x ρ =>
        obtain ⟨_, _, _, out⟩ := ok.2.1 (x :: ρ) ⟨rfl, singleton no⟩
        exact deny (out.2 _ (.head _))

theorem holds_embed (b : Formula) (ρ : List Nat) : Holds O ρ (embed b) ↔ b.Holds ρ := by
  induction b generalizing ρ with
  | atom _ => rfl
  | neg _ ih | ex _ ih => simp only [embed, Holds, Formula.Holds, ih]
  | conj _ _ ib ic => simp only [embed, Holds, Formula.Holds, ib, ic]

/-- Recover a signed implication from the accepted script and the numerical clauses. -/
theorem implication_sound (b : Formula) (p : Path) (s : Bool)
    (ok : ∀ c ∈ clauses b p, c.Valid O) (ρ : List Nat) (h : O ⟨p, s, ρ⟩) :
    if s then b.Holds ρ else ¬ b.Holds ρ := by
  have refute := sound (valid_of_clauses b p ok) _ (implication_checked b p s) ρ (Nat.zero_le _)
  apply Classical.byContradiction
  intro deny
  apply refute
  cases s <;> simp [Holds, holds_embed, h] at deny ⊢ <;> exact deny

end Deduction
end TimeTravelZF.Signed
