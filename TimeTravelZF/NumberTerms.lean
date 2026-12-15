import TimeTravelZF.Stopping
import TimeTravelZF.Signed

/-!
# Arithmetic expressions in the PRA language

Every arithmetic connective and quantifier is compiled to actual first-order syntax.
The strict inequality uses truncated subtraction. Interpretation in the natural numbers
checks the binding convention independently of the intended proof generator.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic
open PRLogic Stopping

namespace Program

def pred : Program 1 := .recNat (.zero 0) (.proj 0)

def add : Program 2 :=
  (Program.recNat (.proj (n := 1) 0) (succ.apply₁ (.proj 1))).apply₂ (.proj 1) (.proj 0)

def mul : Program 2 :=
  (Program.recNat (.zero 1) (add.apply₂ (.proj 1) (.proj 2))).apply₂ (.proj 1) (.proj 0)

def sub : Program 2 :=
  (Program.recNat (.proj (n := 1) 0) (pred.apply₁ (.proj 1))).apply₂ (.proj 1) (.proj 0)

theorem eval_pred (x : Nat) : pred.eval (Fin.cases x Fin.elim0) = x - 1 := by
  cases x <;> rfl

theorem eval_add (x y : Nat) : add.eval (two x y) = x + y := by
  induction y with
  | zero => rfl
  | succ y ih => exact congrArg Nat.succ ih

theorem eval_mul (x y : Nat) : mul.eval (two x y) = x * y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    change add.eval (two (mul.eval (two x y)) x) = _
    rw [eval_add, ih, Nat.mul_succ]

theorem eval_sub (x y : Nat) : sub.eval (two x y) = x - y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    change pred.eval (Fin.cases (sub.eval (two x y)) Fin.elim0) = _
    rw [eval_pred, ih, Nat.sub_sub]

end Program

namespace PRLogic
variable {n m : Nat}

def Term.eval (ρ : Fin n → Nat) : Term n → Nat
  | .var i => ρ i
  | .app f xs => f.eval (fun i ↦ (xs i).eval ρ)

theorem Term.eval_rename (σ : Fin n → Fin m) (ρ : Fin m → Nat) (t : Term n) :
    (t.rename σ).eval ρ = t.eval (ρ ∘ σ) := by
  induction t with
  | var => rfl
  | app f xs ih =>
    simp only [Term.rename, Term.eval, ih]

theorem Term.eval_subst (σ : Fin n → Term m) (ρ : Fin m → Nat) (t : Term n) :
    (t.subst σ).eval ρ = t.eval (fun i ↦ (σ i).eval ρ) := by
  induction t with
  | var => rfl
  | app f xs ih => simp only [Term.subst, Term.eval, ih]

theorem Term.eval_binary (ρ : Fin n → Nat) (p : Program 2) (a b : Term n) :
    (Term.binary p a b).eval ρ = p.eval (two (a.eval ρ) (b.eval ρ)) := by
  apply congrArg p.eval
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j)) i

theorem Term.eval_unary (ρ : Fin n → Nat) (p : Program 1) (a : Term n) :
    (Term.unary p a).eval ρ = p.eval (Fin.cases (a.eval ρ) Fin.elim0) := by
  apply congrArg p.eval
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i

def Formula.Holds : {k : Nat} → (Fin k → Nat) → Formula k → Prop
  | _, _, .falsum => False
  | _, ρ, .eq a b => a.eval ρ = b.eval ρ
  | _, ρ, .imp A B => A.Holds ρ → B.Holds ρ
  | _, ρ, .conj A B => A.Holds ρ ∧ B.Holds ρ
  | _, ρ, .all A => ∀ x, A.Holds (Fin.cases x ρ)
  | _, ρ, .ex A => ∃ x, A.Holds (Fin.cases x ρ)

theorem Formula.holds_rename (σ : Fin n → Fin m) (ρ : Fin m → Nat) (A : Formula n) :
    (A.rename σ).Holds ρ ↔ A.Holds (ρ ∘ σ) := by
  induction A generalizing m with
  | falsum => rfl
  | eq => simp only [rename, Holds, Term.eval_rename]
  | imp _ _ ia ib | conj _ _ ia ib => simp only [rename, Holds, ia, ib]
  | @all k B ih | @ex k B ih =>
    have under (x : Nat) :
        (Fin.cases x ρ : Fin (m+1) → Nat) ∘ Fin.cases 0 (fun i ↦ (σ i).succ) =
          (Fin.cases x (ρ ∘ σ) : Fin (k+1) → Nat) := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    simp only [rename, Holds, ih, under]

theorem Formula.holds_subst (σ : Fin n → Term m) (ρ : Fin m → Nat) (A : Formula n) :
    (A.subst σ).Holds ρ ↔ A.Holds (fun i ↦ (σ i).eval ρ) := by
  induction A generalizing m with
  | falsum => rfl
  | eq => simp only [subst, Holds, Term.eval_subst]
  | imp _ _ ia ib | conj _ _ ia ib => simp only [subst, Holds, ia, ib]
  | @all k B ih | @ex k B ih =>
    have under (x : Nat) :
        (fun i : Fin (k+1) ↦ (Fin.cases (.var 0) (fun j ↦ (σ j).rename Fin.succ) i :
          Term (m+1)).eval (Fin.cases x ρ)) =
          (Fin.cases x (fun j ↦ (σ j).eval ρ) : Fin (k+1) → Nat) := by
      funext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      exact Term.eval_rename Fin.succ (Fin.cases x ρ) (σ j)
    simp only [subst, Holds, ih, under]

end PRLogic

namespace NumberTerms

variable {n : Nat}

/-- A list of terms supplies the arithmetic parameters. -/
def expr (xs : List (Term n)) : Signed.Term → Term n
  | .var i => xs.getD i .zero
  | .zero => .zero
  | .succ a => .unary .succ (expr xs a)
  | .add a b => .binary .add (expr xs a) (expr xs b)
  | .mul a b => .binary .mul (expr xs a) (expr xs b)

def atom (xs : List (Term n)) : Signed.Atom → Formula n
  | .eq a b => .eq (expr xs a) (expr xs b)
  | .lt a b => Formula.neg (.eq (.binary .sub (expr xs b) (expr xs a)) .zero)

def under (xs : List (Term n)) : List (Term (n+1)) :=
  .var 0 :: xs.map (Term.rename Fin.succ)

def formula : {k : Nat} → List (Term k) → Signed.Formula → Formula k
  | _, xs, .atom a => atom xs a
  | _, xs, .neg a => (formula xs a).neg
  | _, xs, .conj a b => .conj (formula xs a) (formula xs b)
  | _, xs, .ex a => .ex (formula (under xs) a)

theorem eval_expr (ρ : Fin n → Nat) (xs : List (Term n)) (a : Signed.Term) :
    (expr xs a).eval ρ = a.eval (xs.map (Term.eval ρ)) := by
  induction a with
  | var i =>
    simp only [expr, Signed.Term.eval, List.getD, List.getElem?_map]
    cases xs[i]? <;> rfl
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih jk =>
    simp only [expr, Signed.Term.eval, Term.eval_binary, Program.eval_add, ih, jk]
  | mul a b ih jk =>
    simp only [expr, Signed.Term.eval, Term.eval_binary, Program.eval_mul, ih, jk]

theorem eval_atom (ρ : Fin n → Nat) (xs : List (Term n)) (d : Signed.Atom) :
    (atom xs d).Holds ρ ↔ d.test (xs.map (Term.eval ρ)) = true := by
  cases d with
  | eq a b => simp only [atom, Formula.Holds, eval_expr, Signed.Atom.test, decide_eq_true_eq]
  | lt a b =>
    simp only [atom, Formula.neg, Formula.Holds, Term.eval_binary, Program.eval_sub,
      eval_expr, Signed.Atom.test, decide_eq_true_eq]
    change (¬ _ - _ = 0) ↔ _
    omega

theorem eval_under (ρ : Fin n → Nat) (xs : List (Term n)) (x : Nat) :
    (under xs).map (Term.eval (Fin.cases x ρ)) = x :: xs.map (Term.eval ρ) := by
  simp only [under, List.map_cons, List.map_map]
  refine congrArg (List.cons x) (congrArg (fun f ↦ List.map f xs) ?_)
  funext t
  exact Term.eval_rename Fin.succ (Fin.cases x ρ) t

theorem eval_formula (ρ : Fin n → Nat) (xs : List (Term n)) (A : Signed.Formula) :
    (formula xs A).Holds ρ ↔ A.Holds (xs.map (Term.eval ρ)) := by
  induction A generalizing n with
  | atom d => exact eval_atom ρ xs d
  | neg a ih => simp only [formula, Formula.neg, Formula.Holds, Signed.Formula.Holds, ih]
  | conj _ _ ih jk => simp only [formula, Formula.Holds, Signed.Formula.Holds, ih, jk]
  | ex _ ih =>
    simp only [formula, Formula.Holds, Signed.Formula.Holds, ih, eval_under]

end NumberTerms
end TimeTravelZF.Arithmetic
