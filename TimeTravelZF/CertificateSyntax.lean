import TimeTravelZF.Maximality
import TimeTravelZF.Pairing

/-! Numerical syntax for the arithmetic deduction checker. The ambient arity
is carried by the sequent. At a composition or application the intermediate
arity is written explicitly, including when the argument list is empty. -/

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate
open PRLogic Coding
variable {n m : Nat}

theorem splitNode {i j a b : Nat} (e : node i a = node j b) : i = j ∧ a = b := by
  have h : pair i a = pair j b := Nat.succ.inj e
  simpa using congrArg unpair h

private theorem congrArg₂ {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β}
    (ha : a = a') (hb : b = b') : f a b = f a' b' := by cases ha; cases hb; rfl

mutual
  def program : {n : Nat} → Program n → Nat
    | _, .zero _ => node 0 0
    | _, .succ => node 1 0
    | _, .proj i => node 2 i.val
    | _, @Program.comp q _ f xs => node 3 (node q (node (program f) (args xs)))
    | _, .recNat f g => node 4 (node (program f) (program g))

  def args : {n m : Nat} → Arguments n m → Nat
    | _, _, .nil => 0
    | _, _, .cons f fs => node (program f) (args fs)
end

theorem programUnique (f : Program n) : ∀ g : Program n, program f = program g → f = g := by
  induction f using Program.rec
    (motive_2 := fun n m xs => ∀ ys : Arguments n m, args xs = args ys → xs = ys) with
  | zero => intro g; cases g <;> simp only [program] <;> intro h <;> first | trivial | exact False.elim (by have := (splitNode h).1; contradiction)
  | succ => intro g; cases g <;> simp only [program] <;> intro h <;> first | trivial | exact False.elim (by have := (splitNode h).1; contradiction)
  | proj i =>
    intro g
    cases g <;> simp only [program] <;> intro h <;> try (have := (splitNode h).1; contradiction)
    exact congrArg Program.proj (Fin.ext (splitNode h).2)
  | comp f xs ih ix =>
    intro g
    cases g <;> simp only [program] <;> intro h <;> try (have := (splitNode h).1; contradiction)
    obtain ⟨rfl,e⟩ := splitNode (splitNode h).2
    exact congrArg₂ Program.comp (ih _ (splitNode e).1) (ix _ (splitNode e).2)
  | recNat f g ih ig =>
    intro z
    cases z <;> simp only [program] <;> intro h <;> try (have := (splitNode h).1; contradiction)
    have e := splitNode (splitNode h).2
    exact congrArg₂ Program.recNat (ih _ e.1) (ig _ e.2)
  | nil ys _ => cases ys; rfl
  | cons f fs ih ix ys h =>
    cases ys
    simp only [args] at h
    exact congrArg₂ Arguments.cons (ih _ (splitNode h).1) (ix _ (splitNode h).2)

def vector : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | _+1, v => node (v 0) (vector (fun i => v i.succ))

theorem vectorUnique (v w : Fin m → Nat) (h : vector v = vector w) : v = w := by
  induction m with
  | zero => exact funext fun i => Fin.elim0 i
  | succ m ih =>
    simp only [vector] at h
    exact funext (Fin.cases (splitNode h).1 fun i =>
      congrFun (ih _ _ (splitNode h).2) i)

def term : Term n → Nat
  | .var i => node 0 i.val
  | @Term.app _ q f xs => node 1 (node q (node (program f) (vector fun i => term (xs i))))

theorem termUnique (a : Term n) : ∀ b : Term n, term a = term b → a = b := by
  induction a with
  | var i =>
    intro b
    cases b <;> simp only [term] <;> intro h
    · exact congrArg Term.var (Fin.ext (splitNode h).2)
    · have := (splitNode h).1; contradiction
  | app f xs ih =>
    intro b
    cases b <;> simp only [term] <;> intro h
    · have := (splitNode h).1; contradiction
    · obtain ⟨rfl,e⟩ := splitNode (splitNode h).2
      have v := vectorUnique _ _ (splitNode e).2
      exact congrArg₂ Term.app (programUnique _ _ (splitNode e).1)
        (funext fun i => ih i _ (congrFun v i))

def formula : {n : Nat} → Formula n → Nat
  | _, .falsum => node 0 0
  | _, .eq a b => node 1 (node (term a) (term b))
  | _, .conj a b => node 2 (node (formula a) (formula b))
  | _, .imp a b => node 3 (node (formula a) (formula b))
  | _, .all a => node 4 (formula a)
  | _, .ex a => node 5 (formula a)

theorem formulaUnique (a : Formula n) : ∀ b : Formula n, formula a = formula b → a = b := by
  induction a <;> intro b <;> cases b <;> simp only [formula] <;> intro h <;>
    try (have := (splitNode h).1; contradiction)
  · trivial
  · have e := splitNode (splitNode h).2
    exact congrArg₂ Formula.eq (termUnique _ _ e.1) (termUnique _ _ e.2)
  · rename_i ih₁ ih₂ _ _
    have e := splitNode (splitNode h).2
    exact congrArg₂ Formula.conj (ih₁ _ e.1) (ih₂ _ e.2)
  · rename_i ih₁ ih₂ _ _
    have e := splitNode (splitNode h).2
    exact congrArg₂ Formula.imp (ih₁ _ e.1) (ih₂ _ e.2)
  · rename_i ih _
    exact congrArg Formula.all (ih _ (splitNode h).2)
  · rename_i ih _
    exact congrArg Formula.ex (ih _ (splitNode h).2)

end TimeTravelZF.Arithmetic.Certificate