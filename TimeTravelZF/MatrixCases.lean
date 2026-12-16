import TimeTravelZF.AtomicProgram

/-! The substitution program traverses two formulas together. At a
negation it exchanges the two formulas, at a binder it raises the two
distinguished indices. A child proof uses just three assumptions, so
its address is independent of the ancestors of this occurrence. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Matrix
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation Clause

def ctx3 (x y : Nat) (A B : Formula) : Ctx := [sameAt x y, image A, (image B).neg]

def Aligned (x y i j : Nat) := i = j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x)

theorem Aligned.related {x y i j : Nat} {A B : Formula} (h : Aligned x y i j) :
    Related (ctx3 x y A B) i j := by
  rcases h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.mem_cons_self ..))
  · exact Or.inr (Or.inr (List.mem_cons_self ..))

inductive Match : Nat → Nat → Nat → Formula → Formula → Prop where
  | atom {n x y : Nat} (r : Rel) {i j k l : Nat} :
      i < n → j < n → k < n → l < n → Aligned x y i k → Aligned x y j l →
      Match n x y (r.atom i j) (r.atom k l)
  | neg {n x y : Nat} {A B} : Match n x y B A → Match n x y A.neg B.neg
  | conj {n x y : Nat} {A B C D} : Match n x y A C → Match n x y B D → Match n x y (A.conj B) (C.conj D)
  | ex {n x y : Nat} {A B} : Match (n+1) (x+1) (y+1) A B → Match n x y A.ex B.ex

theorem renamed {n x y m : Nat} (A : Formula) (sc : A.Scoped m) (σ τ : Nat → Nat)
    (hs : ∀ i, i < m → σ i < n) (ht : ∀ i, i < m → τ i < n)
    (eq : ∀ i, i < m → Aligned x y (σ i) (τ i)) :
    Match n x y (A.rename σ) (A.rename τ) := by
  induction A generalizing n x y m σ τ with
  | eq i j =>
    rw [Formula.scoped_eq] at sc
    exact .atom .eq (hs i sc.1) (hs j sc.2) (ht i sc.1) (ht j sc.2) (eq i sc.1) (eq j sc.2)
  | mem i j =>
    rw [Formula.scoped_mem] at sc
    exact .atom .mem (hs i sc.1) (hs j sc.2) (ht i sc.1) (ht j sc.2) (eq i sc.1) (eq j sc.2)
  | neg A ih =>
    refine .neg (ih sc τ σ ht hs ?_)
    intro i hi
    have e := eq i hi
    unfold Aligned at *
    omega
  | conj A B ih jh =>
    rw [Formula.scoped_conj] at sc
    exact .conj (ih sc.1 σ τ hs ht eq) (jh sc.2 σ τ hs ht eq)
  | ex A ih =>
    rw [Formula.scoped_ex] at sc
    have upBound (f : Nat → Nat) (bound : ∀ i, i < m → f i < n) :
        ∀ i, i < m+1 → up f i < n+1 := by
      rintro (_|i) hi
      · exact Nat.succ_pos _
      · exact Nat.succ_lt_succ (bound _ (Nat.lt_of_succ_lt_succ hi))
    refine .ex (ih sc (up σ) (up τ) (upBound σ hs) (upBound τ ht) ?_)
    rintro (_|i) hi
    · exact Or.inl rfl
    · have e := eq i (Nat.lt_of_succ_lt_succ hi)
      rw [up_succ, up_succ]
      unfold Aligned at *
      omega

theorem instances {n x y : Nat} (A : Formula) (sc : A.Scoped (n+1))
    (hx : x < n) (hy : y < n) : Match n x y (A.instantiate x) (A.instantiate y) := by
  have bound (z : Nat) (hz : z < n) : ∀ i, i < n+1 → push z id i < n := by
    rintro (_|i) hi
    · exact hz
    · exact Nat.lt_of_succ_lt_succ hi
  refine renamed A sc _ _ (bound x hx) (bound y hy) ?_
  rintro (_|i) _
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact Or.inl rfl

def problem (x y : Nat) (A B : Formula) := pair (pair x y) (pair A.code B.code)
def source := leftCode.apply₁ (.proj 0 : Program 2)
def formulas := rightCode.apply₁ (.proj 0 : Program 2)
def first := leftCode.apply₁ formulas
def second := rightCode.apply₁ formulas
def child : Program 2 := .proj 1
def cons (a g : Program 2) := nodeCode.apply₂ a g

def contextWith (renderF : Program 1) (eqP a b : Program 2) :=
  cons (renderF.apply₁ eqP) (cons (renderF.apply₁ a) (extend (renderF.apply₁ b) (constNat 2 0)))

def ctxP := contextWith (render templates) (fixed 0 source) first second

variable (x y : Nat) (A B : Formula) (s : Nat)

theorem eval_first : first.eval (two (problem x y A B) s) = A.code := by
  simp only [first, formulas, problem, app₁, project, first₂, eval_leftCode, eval_rightCode, unpair_pair]

theorem eval_second : second.eval (two (problem x y A B) s) = B.code := by
  simp only [second, formulas, problem, app₁, project, first₂, eval_rightCode, unpair_pair]

theorem eval_source : (fixed 0 source).eval (two (problem x y A B) s) = (Formula.eq x y).code := by
  simp only [fixed, source, problem, app₁, app₂, project, first₂, eval_leftCode, unpair_pair,
    eval_nodeCode, eval_constNat, Formula.code]

theorem eval_ctxP : ctxP.eval (two (problem x y A B) s) = listCode formulaCode (ctx3 x y A B) := by
  have aux (f : Program 1) (a b c : Program 2) (ρ : Fin 2 → Nat) :
      (contextWith f a b c).eval ρ = node (f.eval (Fin.cases (a.eval ρ) Fin.elim0))
        (node (f.eval (Fin.cases (b.eval ρ) Fin.elim0))
          (node (node 8 (f.eval (Fin.cases (c.eval ρ) Fin.elim0))) 0)) := by
    simp only [contextWith, cons, extend, fixed, app₁, app₂, eval_constNat, eval_nodeCode]
  rw [ctxP, aux, eval_first, eval_second, eval_source, eval_render, eval_render, eval_render]
  rfl

def atomicCase (f : Program 2) :=
  f.apply₂ (pairCode.apply₂ (bodyP first) (bodyP second)) ctxP

theorem atom_eq (r : Rel) (i j : Nat) : body (r.atom i j).code = pair i j := by
  cases r <;> simp only [Rel.atom, Formula.code, body_node]

theorem eval_atomicCase (f : Program 2) (r : Rel) (i j k l : Nat) :
    (atomicCase f).eval (two (problem x y (r.atom i j) (r.atom k l)) s) =
    f.eval (two (pair (pair i j) (pair k l))
      (listCode formulaCode (ctx3 x y (r.atom i j) (r.atom k l)))) := by
  rw [atomicCase, app₂, app₂, eval_bodyP, eval_bodyP, eval_first, eval_second,
    atom_eq, atom_eq, eval_pairCode, eval_ctxP]

end TimeTravelZF.Aux.Replay.Numeric.Source.Matrix
