import TimeTravelZF.SourceErasure

/-! To certify a whole script, it suffices to produce the three
nonlogical leaf addresses. The induction retains every context and
identifies the result with the erasure of the original interpreter. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source
open Arithmetic Coding Stopping ZF ZF.Bisimulation
open ZF.ScriptStack (Builds action)

def output (d : Script) {n : Nat} {Γ : Context}
    (ok : d.check n Γ = true) (sc : Script.ScopedContext n Γ) :=
  address (tree d ok sc) (target templates Γ)

structure Leaves (r e a : Program 2) : Prop where
  refl : ∀ {n Γ} i (ok : (Script.refl i).check n Γ = true) (sc : Script.ScopedContext n Γ),
    r.eval (two i (contextCode Γ)) = output _ ok sc
  replace : ∀ {n Γ} i j B (ok : (Script.replace i j B).check n Γ = true)
    (sc : Script.ScopedContext n Γ),
    e.eval (two (pair i (pair j B.code)) (contextCode Γ)) = output _ ok sc
  ax : ∀ {n Γ} I (ok : (Script.ax I).check n Γ = true) (sc : Script.ScopedContext n Γ),
    a.eval (two I.code (contextCode Γ)) = output _ ok sc

theorem test_some {P : Prop} [Decidable P] {xs ys : List ScriptStack.Frame} :
    ScriptStack.test P xs = some ys ↔ P ∧ xs = ys := by
  by_cases h : P <;> simp [ScriptStack.test, h]

theorem finish {f : Program 2} {d : Script} {n : Nat} {Γ : Context}
    {children : List ScriptStack.Frame} {vs : List Nat} {v : Nat}
    (sub : Builds (action f) children vs)
    (rule : Produces f d n Γ vs v)
    (h : ScriptStack.expand ⟨d.code,n,Γ⟩ = some children) :
    Builds (action f) [⟨d.code,n,Γ⟩] [v] :=
  .rule h sub .nil rule

theorem target_cons (A : Formula) (Γ : Context) :
    target templates (A :: Γ) = tr templates A :: target templates Γ := rfl

theorem tr_neg (A : Formula) : tr templates A.neg = (tr templates A).neg := rfl

variable {r e a : Program 2}

theorem assembled (leaves : Leaves r e a) (d : Script) {n : Nat} {Γ : Context}
    (ok : d.check n Γ = true) (sc : Script.ScopedContext n Γ) :
    Builds (action (combine templates r e a)) [⟨d.code,n,Γ⟩] [output d ok sc] := by
  induction d generalizing n Γ with
  | clash A =>
    refine finish .nil (clash_action templates r e a n Γ A) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      bind, Option.bind_some, test_some, and_true]
    simpa only [Script.check, decide_eq_true_eq] using ok
  | refl i =>
    rw [← leaves.refl i ok sc]
    refine finish .nil (refl_action templates r e a n Γ i) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, test_some, and_true]
    simpa only [Script.check, decide_eq_true_eq] using ok
  | replace i j B =>
    rw [← leaves.replace i j B ok sc]
    refine finish .nil (replace_action templates r e a n Γ B i j) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      unpair_pair, bind, Option.bind_some, test_some, and_true]
    simpa only [Script.check, decide_eq_true_eq] using ok
  | ax I =>
    rw [← leaves.ax I ok sc]
    refine finish .nil (ax_action templates r e a n Γ I) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, AxiomInstance.decode_code,
      bind, Option.bind_some, test_some, and_true]
    simpa only [Script.check, decide_eq_true_eq] using ok
  | arbitrary d ih =>
    have valid : d.check (n+1) (Γ.map Formula.lift) = true := ok
    have sub := ih valid sc.lift
    rw [output, target_lift] at sub
    rw [output]; erw [tree_fresh valid sc]
    refine finish sub (arbitrary_action templates r e a n Γ d _) ?_
    rw [Script.code, ScriptStack.expand_node]
    rfl
  | unpack A B d ih =>
    have valid := ok
    simp only [Script.check, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨ha,hb⟩ := (Formula.scoped_conj _ _ _).mp (sc _ valid.1)
    have sub := ih valid.2 ((sc.cons hb).cons ha)
    rw [output, target_cons, target_cons] at sub
    refine finish sub (unpack_action templates r e a n Γ A B d _) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      unpair_pair, bind, Option.bind_some, test_some, valid.1, and_self]
  | split A B l u ih jh =>
    have valid := ok
    simp only [Script.check, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨ha,hb⟩ := (Formula.scoped_conj _ _ _).mp (sc (A.conj B).neg valid.1.1)
    have left := ih valid.1.2 (sc.cons ha)
    have right := jh valid.2 (sc.cons hb)
    rw [output, target_cons, tr_neg] at left right
    refine finish (left.append right) (split_action templates r e a n Γ A B l u _ _) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      unpair_pair, bind, Option.bind_some, test_some, valid.1.1, List.cons_append, List.nil_append,
      and_self]
  | witness A d ih =>
    have valid := ok
    simp only [Script.check, Bool.and_eq_true, decide_eq_true_eq] at valid
    have body := (Formula.scoped_ex _ _).mp (sc _ valid.1)
    have sub := ih valid.2 (sc.lift.cons body)
    rw [output, target_cons, target_lift] at sub
    rw [output, tree_witness ok sc valid.2 (sc.lift.cons body)]
    refine finish sub (witness_action templates r e a n Γ A d _) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      unpair_pair, bind, Option.bind_some, test_some, valid.1, and_self]
  | instanceAt A i d ih =>
    have valid := ok
    simp only [Script.check, Bool.and_eq_true, decide_eq_true_eq] at valid
    have body := (Formula.scoped_ex _ _).mp (sc A.ex.neg valid.1.2)
    have scope : Script.ScopedContext n ((A.instantiate i).neg :: Γ) :=
      sc.cons (Formula.scoped_instantiate body valid.1.1)
    have sub := ih valid.2 scope
    rw [output, target_cons, tr_neg, tr_inst] at sub
    rw [output, tree_instance ok sc valid.2 scope]
    refine finish sub (instance_action templates r e a n Γ A d _ i) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      unpair_pair, bind, Option.bind_some, test_some, valid.1.1, valid.1.2, and_self]
  | doubleNeg A d ih =>
    have valid := ok
    simp only [Script.check, Bool.and_eq_true, decide_eq_true_eq] at valid
    have sub := ih valid.2 (sc.cons (sc A.neg.neg valid.1))
    rw [output, target_cons] at sub
    refine finish sub (double_action templates r e a n Γ A d _) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      unpair_pair, bind, Option.bind_some, test_some, valid.1, and_self]
  | cut A l u ih jh =>
    have valid := ok
    simp only [Script.check, Bool.and_eq_true, decide_eq_true_eq] at valid
    have left := ih valid.1.2 (sc.cons valid.1.1)
    have right := jh valid.2 (sc.cons valid.1.1)
    rw [output, target_cons] at left right
    rw [tr_neg] at right
    refine finish (left.append right) (cut_action templates r e a n Γ A l u _ _) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      unpair_pair, bind, Option.bind_some, test_some, valid.1.1, List.cons_append, List.nil_append,
      and_self]

private theorem select_some {α β : Type} {x : Option α} {v : α} (eq : x = some v)
    (no : x = none → β) (yes : ∀ d, x = some d → β) :
    (Option.casesOn (motive := fun t => x = t → β) x no yes rfl) = yes v eq := by
  subst x
  rfl

private theorem reduce_transport {α β : Type} {x y : α} (h : x = y)
    (f : x = y → β) (e : y = x) (r : x = x) :
    Eq.ndrec (motive := fun z => x = z → β) f e r = f h := by
  subst y
  rfl

theorem fromLeaves (leaves : Leaves r e a) : Assembles (combine templates r e a) := by
  intro p t read
  unfold compileTree compileCode at read
  split at read
  next ok =>
    cases Option.some.inj read
    cases eq : Script.decode p with
    | none => simp [ContradictionZF, eq] at ok
    | some d =>
      have checked : d.check 0 [] = true := by simpa [ContradictionZF, eq, Script.contradiction] using ok
      have h := assembled leaves d checked (by simp [Script.ScopedContext])
      rw [Script.decode_some.mp eq] at h
      unfold refuteCode
      rw [select_some eq]
      erw [reduce_transport eq]
      exact h
  · contradiction

theorem fromLeaves_prefix (leaves : Leaves r e a) {p : Nat}
    (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1) (i : Nat) :
    let c := combine templates r e a
    let n := (budgetWith c).eval (Fin.cases p Fin.elim0)
    boardMoves.legal.eval (two n ((history .nodeCode (strategyWith c)).eval (three i n p))) = 1 :=
  script_prefix (fromLeaves leaves) ok i

end TimeTravelZF.Aux.Replay.Numeric.Source
