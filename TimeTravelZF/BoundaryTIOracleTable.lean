import TimeTravelZF.BoundaryTIAnswerExists
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Answers
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {xs : List (Term n)}
variable {A B : Signed.Formula} {q r : Term n}


/-- Indices refer only to signed subformulas of the conclusion. -/
structure Entry where
  sign : Bool
  body : Signed.Formula

def table (A : Signed.Formula) : List Entry :=
  ⟨true,A⟩ :: ⟨false,A⟩ :: match A with
    | .atom _ => []
    | .neg B | .ex B => table B
    | .conj B C => table B ++ table C

theorem root (A : Signed.Formula) (s : Bool) : Entry.mk s A ∈ table A := by
  rw [table.eq_def]
  cases s <;> simp

theorem children {s : Bool} (h : Entry.mk s A ∈ table B) : table A ⊆ table B := by
  induction B with
  | atom d =>
    rw [table] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Entry.mk.injEq] at h
    rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact List.Subset.refl _
  | neg C ih | ex C ih =>
    rw [table] at h ⊢
    simp only [List.mem_cons,Entry.mk.injEq] at h
    rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ | h
    · rw [table]; exact List.Subset.refl _
    · rw [table]; exact List.Subset.refl _
    · exact fun _ e => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h e))
  | conj C D ih jh =>
    rw [table] at h ⊢
    simp only [List.mem_cons,Entry.mk.injEq,List.mem_append] at h
    rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ | h | h
    · rw [table]; exact List.Subset.refl _
    · rw [table]; exact List.Subset.refl _
    · exact fun _ e => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (ih h e)))
    · exact fun _ e => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (jh h e)))

/-- An out-of-range index fails the test. A successful lookup supplies
the predicate at the selected occurrence, even for repeated formulas. -/
def lookup (key : Term n) (P : Entry → Formula n) : Nat → List Entry → Formula n
  | _, [] => .falsum
  | i, e::es => .imp (Formula.conj (.eq key (.numeral i)) (P e)).neg (lookup key P (i+1) es)

variable {key : Term n} {P : Entry → Formula n} {e : Entry} {i : Nat}

def includeRow {i j : Nat} {es : List Entry} (atIndex : es[j]? = some e)
    (idx : Proof Δ (.eq key (.numeral (i+j)))) (h : Proof Δ (P e)) :
    Proof Δ (lookup key P i es) := by
  cases es with
  | nil => simp at atIndex
  | cons a as =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atIndex
      subst a
      exact .impIntro (.absurd (.impElim (.logical (.premise .zero))
        (.conjIntro (PRA.under _ idx) (PRA.under _ h))))
    | succ j =>
      rw [show i+j.succ = i+1+j by omega] at idx
      exact .impIntro (PRA.under _ (includeRow (es := as) (i := i+1) (j := j) atIndex idx h))

termination_by structural es

def miss (ds : List Entry) (l : Nat) (lt : i < l) (a₀ : Proof Δ (.eq key (.numeral i)))
    (h₀ : Proof Δ (lookup key P l ds)) : Proof Δ .falsum := by
  cases ds with
  | nil => exact h₀
  | cons d ds =>
    exact miss ds (l+1) (by omega) a₀ (.impElim h₀ (.impIntro
      (.impElim (TreeScan.Travel.Anchor.distinct i l (by omega))
        ((PRA.under _ a₀.symmEq).eqTrans (.conjLeft (.logical (.premise .zero)))))))
termination_by structural ds

def readRow {Δ : List (Formula n)} {i j : Nat} {es : List Entry} (atIndex : es[j]? = some e)
    (idx : Proof Δ (.eq key (.numeral (i+j)))) (h : Proof Δ (lookup key P i es)) :
    Proof Δ (P e) := by
  cases es with
  | nil => simp at atIndex
  | cons a as =>
    refine casesOf h ?_ ?_
    · cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at atIndex
        subst a
        exact .conjRight (.logical (.premise .zero))
      | succ j =>
        exact .absurd (.impElim (TreeScan.Travel.Anchor.distinct i (i+j.succ) (by omega))
          ((Proof.conjLeft (Proof.logical (.premise .zero))).symmEq.eqTrans (PRA.under _ idx)))
    · cases j with
      | zero =>
        exact .absurd (miss as (i+1) (by omega) (PRA.under _ idx) (.logical (.premise .zero)))
      | succ j =>
        rw [show i+j.succ = i+1+j by omega] at idx
        exact readRow (es := as) (i := i+1) (j := j) atIndex (PRA.under _ idx) (.logical (.premise .zero))

termination_by structural es
end TimeTravelZF.Inaccessible.Induction.Answers
