import TimeTravelZF.ScriptDriver
import TimeTravelZF.RenameProgram

/-!
# The eleven local ZF rules on numerical stacks

A rule sees a frame and the stack below it. Its result is zero on failure.
On success it appends the old stack below the new obligations and adds one
to the resulting stack code. Each child of a binary rule retains its own
context. A malformed formula field is rejected even if another test would
already be enough to reject the rule.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program
open Coding Stopping ZF ZF.ScriptStack

namespace Rule

private abbrev P := Program 2
private def left (x : P) := leftCode.apply₁ x
private def right (x : P) := rightCode.apply₁ x
private def cell (x y : P) := nodeCode.apply₂ x y
private def pairOf (x y : P) := pairCode.apply₂ x y
private def inc (x : P) := succ.apply₁ x
private def fail : P := .zero 2
private def script : P := left (.proj 0)
private def vars : P := left (right (.proj 0))
private def ctx : P := right (right (.proj 0))
private def tail : P := .proj 1
private def tag : P := left (pred.apply₁ script)
private def p : P := right (pred.apply₁ script)
private def a := left p
private def r := right p
private def b := left r
private def q := right r
private def eqCode (x y : P) := cell (constNat 2 0) (pairOf x y)
private def neg (x : P) := cell (constNat 2 2) x
private def conj (x y : P) := cell (constNat 2 3) (pairOf x y)
private def ex (x : P) := cell (constNat 2 4) x
private def put (d n g rest : P) := cell (pairOf d (pairOf n g)) rest
private def lifted := (contextMap formulaLift).apply₁ ctx
private def inst (x i : P) := formulaInstantiate.apply₂ x i

/-- Accept exactly the numerical value one. -/
private def gate (x yes : P) :=
  ifLt x (constNat 2 1) fail (ifLt x (constNat 2 2) yes fail)

private def present (x yes : P) := gate (contextMember.apply₂ ctx x) yes
private def scopeTest (n x yes : P) := gate (scopedZF.apply₂ n x) yes
private def nonzero (x yes : P) := ifZero.apply₃ x fail yes
private def formula (x yes : P) := nonzero (ArityProgram.setArity.apply₁ x) yes

/-- The axiom renderer must return zero for malformed or ill-scoped instances. -/
def Renders (ax : Program 1) : Prop :=
  ∀ i, ax.eval (Fin.cases i Fin.elim0) =
    match AxiomInstance.decode i with
    | none => 0
    | some I => if I.WellScoped then I.formula.code else 0

def branch (ax : Program 1) : Nat → Program 2
  | 0 => formula p (present p (present (neg p) (inc tail)))
  | 1 => present (neg (eqCode p p)) (inc tail)
  | 2 => formula q (scopeTest (inc vars) q (present (eqCode a b)
      (present (inst q a) (present (neg (inst q b)) (inc tail)))))
  | 3 =>
    let x := ax.apply₁ p
    nonzero x (present (neg x) (inc tail))
  | 4 => inc (put p (inc vars) lifted tail)
  | 5 => formula a (formula b (present (conj a b)
      (inc (put q vars (cell a (cell b ctx)) tail))))
  | 6 => formula a (formula b (present (neg (conj a b))
      (inc (put (left q) vars (cell (neg a) ctx)
        (put (right q) vars (cell (neg b) ctx) tail)))))
  | 7 => formula a (present (ex a) (inc (put r (inc vars) (cell a lifted) tail)))
  | 8 => formula a (ifLt b vars (present (neg (ex a))
      (inc (put q vars (cell (neg (inst a b)) ctx) tail))) fail)
  | 9 => formula a (present (neg (neg a)) (inc (put r vars (cell a ctx) tail)))
  | 10 => formula a (scopeTest vars a (inc (put b vars (cell a ctx)
      (put q vars (cell (neg a) ctx) tail))))
  | _ => fail

private def inputs (t v n : Nat) (Γ : Context) (xs : List Frame) :=
  two (frameCode ⟨node t v, n, Γ⟩) (stackCode xs)

private def pack (xs : List Frame) (out : Option (List Frame)) :=
  stateCode (out.map (· ++ xs))

private theorem packed_test (xs : List Frame) (Q : Prop) [Decidable Q] (ys : List Frame) :
    pack xs (test Q ys) = if Q then stackCode (ys ++ xs) + 1 else 0 := by
  by_cases h : Q <;> simp [pack, test, h, stateCode]

private theorem packed_none (xs : List Frame) : pack xs none = 0 := rfl

private theorem packed_some (xs ys : List Frame) :
    pack xs (some ys) = stackCode (ys ++ xs) + 1 := rfl

private theorem eval_fail (ρ : Fin 2 → Nat) : fail.eval ρ = 0 := rfl

private theorem eval_gate (x y : P) (ρ : Fin 2 → Nat) :
    (gate x y).eval ρ = if x.eval ρ = 1 then y.eval ρ else 0 := by
  simp only [gate, eval_ifLt, eval_constNat, eval_fail]
  split <;> split <;> first | omega | split <;> omega

private theorem eval_nonzero (x y : P) (ρ : Fin 2 → Nat) :
    (nonzero x y).eval ρ = if x.eval ρ = 0 then 0 else y.eval ρ := by
  rw [nonzero, app₃, eval_ifZero, eval_fail]

private theorem eval_inc (x : P) (ρ : Fin 2 → Nat) :
    (inc x).eval ρ = x.eval ρ + 1 := rfl

private theorem eval_ctx (t v n : Nat) (Γ : Context) (xs : List Frame) :
    ctx.eval (inputs t v n Γ xs) = contextCode Γ := by
  simp only [inputs, frameCode, ctx, right, app₁, project, first₂,
    eval_rightCode, unpair_pair]

private theorem eval_vars (t v n : Nat) (Γ : Context) (xs : List Frame) :
    vars.eval (inputs t v n Γ xs) = n := by
  simp only [inputs, frameCode, vars, right, left, app₁, project, first₂,
    eval_rightCode, eval_leftCode, unpair_pair]

private theorem eval_tail (t v n : Nat) (Γ : Context) (xs : List Frame) :
    tail.eval (inputs t v n Γ xs) = stackCode xs := rfl

private theorem eval_script (f : Frame) (k : Nat) :
    script.eval (two (frameCode f) k) = f.code := (eval_fields_pair _ _).1

private theorem eval_tag (t v n : Nat) (Γ : Context) (xs : List Frame) :
    tag.eval (inputs t v n Γ xs) = t := by
  rw [tag, left, app₁, app₁, inputs, eval_script]
  exact (eval_fields_node _ _).1

private theorem eval_p (t v n : Nat) (Γ : Context) (xs : List Frame) :
    p.eval (inputs t v n Γ xs) = v := by
  rw [p, right, app₁, app₁, inputs, eval_script]
  exact (eval_fields_node _ _).2

private theorem eval_lifted (t v n : Nat) (Γ : Context) (xs : List Frame) :
    lifted.eval (inputs t v n Γ xs) = contextCode (Γ.map Formula.lift) := by
  rw [lifted, app₁, eval_ctx, eval_contextMap formulaLift Formula.lift eval_formulaLift]

private theorem scoped_ok (n : Nat) (A : Formula) :
    scopedZF.eval (two n A.code) = 1 ↔ A.Scoped n := by
  rw [eval_scopedZF]
  constructor
  · rintro ⟨B, eq, scope⟩
    have h := Formula.decode_some.mpr eq
    rw [Formula.decode_code, Option.some.injEq] at h
    exact h.symm ▸ scope
  · exact fun h ↦ ⟨_, rfl, h⟩

private theorem eval_formula (x yes : P) (ρ : Fin 2 → Nat) (xs : List Frame)
    (k : Formula → Option (List Frame)) (v : Nat) (hx : x.eval ρ = v)
    (child : ∀ A : Formula, v = A.code → yes.eval ρ = pack xs (k A)) :
    (formula x yes).eval ρ = pack xs (Formula.decode v >>= k) := by
  rw [formula, eval_nonzero, app₁, hx, ArityProgram.eval_setArity]
  cases h : Formula.decode v with
  | none => simp [ZF.Arity.f, h, packed_none]
  | some A =>
    have eq := Formula.decode_some.mp h
    simp only [ZF.Arity.f, h, Nat.succ_ne_zero, ↓reduceIte]
    exact child A eq.symm

private theorem both (Q R : Prop) [Decidable Q] [Decidable R] (x : Nat) :
    (if Q ∧ R then x else 0) = if Q then (if R then x else 0) else 0 := by
  by_cases h : Q <;> simp [h]

private theorem neg_code (A : Formula) : node 2 A.code = A.neg.code := rfl
private theorem conj_code (A B : Formula) :
    node 3 (pair A.code B.code) = (A.conj B).code := rfl
private theorem eq_code (i j : Nat) : node 0 (pair i j) = (Formula.eq i j).code := rfl
private theorem ex_code (A : Formula) : node 4 A.code = A.ex.code := rfl

private theorem code_pos (A : Formula) : A.code ≠ 0 := by
  cases A <;> exact Nat.succ_ne_zero _

private theorem eval_axiom (ax : Program 1) (ok : Renders ax)
    (v n : Nat) (Γ : Context) (xs : List Frame) :
    (branch ax 3).eval (inputs 3 v n Γ xs) = pack xs (expandAt n Γ 3 v) := by
  unfold Renders at ok
  simp only [branch, expandAt, eval_nonzero, present, eval_gate, neg, cell, app₁, app₂,
    eval_constNat, eval_nodeCode, eval_p, eval_ctx, eval_tail, eval_inc, ok]
  cases h : AxiomInstance.decode v with
  | none => rfl
  | some I =>
    by_cases hw : I.WellScoped
    · simp only [hw, ↓reduceIte, code_pos, neg_code, eval_contextMember,
        Option.bind_eq_bind, Option.bind_some,
        packed_test, true_and, List.nil_append]
    · simp [hw, packed_test]

/- Once all formula fields have decoded, only computation in the constructors
   and the tests for membership, scope and freshness remain. -/
local macro "finish_rule" : tactic => `(tactic|
  simp only [present, scopeTest, eval_gate, eval_ifLt, eval_fail, eval_inc, put, a, b, r, q,
    neg, eqCode, ex, conj, inst, left, right, cell, pairOf, app₁, app₂, eval_constNat,
    eval_leftCode, eval_rightCode, eval_p, eval_tail, eval_vars, eval_ctx, eval_lifted,
    eval_nodeCode, eval_pairCode, eval_formulaInstantiate, neg_code, eq_code, ex_code,
    conj_code, eval_contextMember, scoped_ok, packed_test, packed_some, both,
    List.cons_append, List.nil_append, stackCode, frameCode, contextCode_cons, *])

local macro "read_formula" : tactic => `(tactic|
  (apply eval_formula
   · simp only [a, b, r, q, left, right, app₁, eval_leftCode, eval_rightCode, eval_p]
   intro A hA))

private theorem eval_branch (ax : Program 1) (ok : Renders ax)
    (t v n : Nat) (Γ : Context) (xs : List Frame) :
    (branch ax t).eval (inputs t v n Γ xs) = pack xs (expandAt n Γ t v) := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t
  · simp only [branch, expandAt]
    read_formula
    finish_rule
  · simp only [branch, expandAt]
    finish_rule
  · simp only [branch, expandAt]
    read_formula
    finish_rule
  · exact eval_axiom ax ok v n Γ xs
  · simp only [branch, expandAt]
    finish_rule
  · simp only [branch, expandAt]
    read_formula
    read_formula
    finish_rule
  · simp only [branch, expandAt]
    read_formula
    read_formula
    finish_rule
  · simp only [branch, expandAt]
    read_formula
    finish_rule
  · simp only [branch, expandAt]
    read_formula
    finish_rule
  · simp only [branch, expandAt]
    read_formula
    finish_rule
  · simp only [branch, expandAt]
    read_formula
    finish_rule
  · rfl

/-- Compile the finite dispatch on tags into a nested zero test. -/
private def choose (f : Nat → P) : Nat → P → P
  | 0, _ => fail
  | k + 1, x => ifZero.apply₃ x (f 0) (choose (fun j ↦ f (j+1)) k (pred.apply₁ x))

private theorem eval_choose (f : Nat → P) (k : Nat) (x : P) (ρ : Fin 2 → Nat)
    (h : ∀ j, k ≤ j → f j = fail) :
    (choose f k x).eval ρ = (f (x.eval ρ)).eval ρ := by
  induction k generalizing f x with
  | zero => rw [choose, h _ (Nat.zero_le _)]
  | succ k ih =>
    rw [choose, app₃, eval_ifZero, ih _ _ (fun j hj ↦ h _ (Nat.succ_le_succ hj)), app₁, eval_pred]
    cases x.eval ρ <;> rfl

def expandProgram (ax : Program 1) : Program 2 :=
  nonzero script (choose (branch ax) 11 tag)

theorem eval_expandProgram (ax : Program 1) (ok : Renders ax)
    (f : Frame) (xs : List Frame) :
    (expandProgram ax).eval (two (frameCode f) (stackCode xs)) =
      stateCode (step (some (f :: xs))) := by
  have beyond : ∀ j, 11 ≤ j → branch ax j = fail := by
    intro j h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    rfl
  obtain ⟨d, n, Γ⟩ := f
  rw [expandProgram, eval_nonzero, eval_script, step]
  cases d with
  | zero => rfl
  | succ m =>
    obtain ⟨t, v, eq⟩ : ∃ t v, m + 1 = node t v :=
      ⟨_, _, congrArg Nat.succ (pair_unpair m).symm⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte, eval_choose _ _ _ _ beyond]
    rw [eq, expand_node]
    change (branch ax (tag.eval (inputs t v n Γ xs))).eval (inputs t v n Γ xs) = _
    rw [eval_tag, eval_branch ax ok]
    rfl

end Rule
end TimeTravelZF.Arithmetic.Program
