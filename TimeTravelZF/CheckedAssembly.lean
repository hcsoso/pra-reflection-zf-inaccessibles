import TimeTravelZF.SourceAxioms

/-! The compiler may share a closed proof at different depths. Its
output then need not coincide with the original interpreter's tree.
The checker below still has to accept that very output. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source
open Arithmetic Coding Stopping ZF ZF.Bisimulation
open ZF.ScriptStack (Builds action)

def ReflOK (r : Program 2) : Prop :=
  ∀ {n Γ} i, (Script.refl i).check n Γ = true → Script.ScopedContext n Γ →
    Realizes (r.eval (two i (contextCode Γ))) n (target templates Γ)

def ReplaceOK (e : Program 2) : Prop :=
  ∀ {n Γ} i j B, (Script.replace i j B).check n Γ = true → Script.ScopedContext n Γ →
    Realizes (e.eval (two (pair i (pair j B.code)) (contextCode Γ))) n (target templates Γ)

def AxiomOK (a : Program 2) : Prop :=
  ∀ {n Γ} I, (Script.ax I).check n Γ = true → Script.ScopedContext n Γ →
    Realizes (a.eval (two I.code (contextCode Γ))) n (target templates Γ)

theorem refl_ok : ReflOK reflexivity := by
  intro n Γ i ok sc
  simp only [Script.check, decide_eq_true_eq] at ok
  exact realizes_refl ((Formula.scoped_eq _ _ _).mp (sc (Formula.eq i i).neg ok)).1 ok

theorem ax_ok {sep rep : Program 2} (hs : SchemaOK .separation sep)
    (hr : SchemaOK .replacement rep) : AxiomOK (axiomsP sep rep) := by
  intro n Γ I ok sc
  simp only [Script.check, decide_eq_true_eq] at ok
  exact realizes_axioms hs hr I ok.1 ok.2 sc

private theorem fresh_checked {n : Nat} {Γ : Ctx} {t : Tree}
    (ht : t.check (n+1) 0 (Γ.map F.lift) = true) :
    (freshTree Γ t).check n 0 Γ = true := by
  simp only [freshTree, Tree.check, Bool.and_eq_true, decide_eq_true_eq, containsAt_iff,
    selectable_iff, List.map_cons, ht, and_true]
  exact ⟨⟨⟨Nat.zero_le _, Nat.zero_le _⟩, List.mem_cons_self ..,
    fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)⟩, List.mem_cons_self ..⟩

theorem checked_assembly {r e a : Program 2} (hr : ReflOK r) (he : ReplaceOK e)
    (ha : AxiomOK a) (d : Script) {n : Nat} {Γ : Context}
    (ok : d.check n Γ = true) (sc : Script.ScopedContext n Γ) :
    ∃ t : Tree, t.check n 0 (target templates Γ) = true ∧
      Internal.Stock.SupportedTree t (target templates Γ) ∧
      Builds (action (combine templates r e a)) [⟨d.code,n,Γ⟩] [address t (target templates Γ)] := by
  induction d generalizing n Γ with
  | clash A =>
    have valid : A ∈ Γ ∧ A.neg ∈ Γ := by simpa only [Script.check, decide_eq_true_eq] using ok
    refine ⟨.clash (tr templates A), ?_, Internal.Stock.noLeaves (by rfl), ?_⟩
    · rw [Tree.check, Bool.and_eq_true, containsAt_iff, containsAt_iff]
      exact ⟨tr_mem valid.1, tr_mem valid.2⟩
    refine finish .nil (clash_action templates r e a n Γ A) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      bind, Option.bind_some, test_some, and_true]
    simpa only [Script.check, decide_eq_true_eq] using ok
  | refl i =>
    obtain ⟨t,ht,cov,eq⟩ := hr i ok sc
    refine ⟨t,ht,cov,?_⟩
    rw [← eq]
    refine finish .nil (refl_action templates r e a n Γ i) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, test_some, and_true]
    simpa only [Script.check, decide_eq_true_eq] using ok
  | replace i j B =>
    obtain ⟨t,ht,cov,eq⟩ := he i j B ok sc
    refine ⟨t,ht,cov,?_⟩
    rw [← eq]
    refine finish .nil (replace_action templates r e a n Γ B i j) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      unpair_pair, bind, Option.bind_some, test_some, and_true]
    simpa only [Script.check, decide_eq_true_eq] using ok
  | ax I =>
    obtain ⟨t,ht,cov,eq⟩ := ha I ok sc
    refine ⟨t,ht,cov,?_⟩
    rw [← eq]
    refine finish .nil (ax_action templates r e a n Γ I) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, AxiomInstance.decode_code,
      bind, Option.bind_some, test_some, and_true]
    simpa only [Script.check, decide_eq_true_eq] using ok
  | arbitrary d ih =>
    have valid : d.check (n+1) (Γ.map Formula.lift) = true := ok
    obtain ⟨t,ht,cov,sub⟩ := ih valid sc.lift
    rw [target_lift] at ht cov sub
    refine ⟨freshTree _ t, fresh_checked ht, ?_, ?_⟩
    · simpa only [Internal.Stock.SupportedTree, Internal.Stock.Covered, freshTree,
        Internal.Stock.collect, Internal.Stock.arithmetic, Bool.false_eq_true, ite_false, List.append_nil] using cov
    refine finish sub (arbitrary_action templates r e a n Γ d _) ?_
    rw [Script.code, ScriptStack.expand_node]
    rfl
  | unpack A B d ih =>
    have valid := ok
    simp only [Script.check, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨ha,hb⟩ := (Formula.scoped_conj _ _ _).mp (sc _ valid.1)
    obtain ⟨t,ht,cov,sub⟩ := ih valid.2 ((sc.cons hb).cons ha)
    rw [target_cons, target_cons] at ht cov sub
    refine ⟨.unpack (tr templates A) (tr templates B) t, ?_, cov, ?_⟩
    · rw [Tree.check, Bool.and_eq_true, containsAt_iff]
      exact ⟨tr_mem valid.1,ht⟩
    refine finish sub (unpack_action templates r e a n Γ A B d _) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      unpair_pair, bind, Option.bind_some, test_some, valid.1, and_self]
  | split A B l u ih jh =>
    have valid := ok
    simp only [Script.check, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨ha,hb⟩ := (Formula.scoped_conj _ _ _).mp (sc (A.conj B).neg valid.1.1)
    obtain ⟨ltree,hl,cl,left⟩ := ih valid.1.2 (sc.cons ha)
    obtain ⟨rtree,hright,cr,right⟩ := jh valid.2 (sc.cons hb)
    rw [target_cons, tr_neg] at hl hright cl cr left right
    refine ⟨.split (tr templates A) (tr templates B) ltree rtree, ?_, Internal.Stock.both cl cr rfl, ?_⟩
    · simp only [Tree.check, Bool.and_eq_true, containsAt_iff]
      exact ⟨⟨tr_mem valid.1.1,hl⟩,hright⟩
    refine finish (left.append right) (split_action templates r e a n Γ A B l u _ _) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      unpair_pair, bind, Option.bind_some, test_some, valid.1.1, List.cons_append, List.nil_append,
      and_self]
  | witness A d ih =>
    have valid := ok
    simp only [Script.check, Bool.and_eq_true, decide_eq_true_eq] at valid
    have body := (Formula.scoped_ex _ _).mp (sc _ valid.1)
    obtain ⟨t,ht,cov,sub⟩ := ih valid.2 (sc.lift.cons body)
    rw [target_cons, target_lift] at ht cov sub
    refine ⟨.witness (tr templates A) t, ?_, cov, ?_⟩
    · rw [Tree.check, Bool.and_eq_true, containsAt_iff]
      exact ⟨tr_mem valid.1,ht⟩
    refine finish sub (witness_action templates r e a n Γ A d _) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      unpair_pair, bind, Option.bind_some, test_some, valid.1, and_self]
  | instanceAt A i d ih =>
    have valid := ok
    simp only [Script.check, Bool.and_eq_true, decide_eq_true_eq] at valid
    have body := (Formula.scoped_ex _ _).mp (sc A.ex.neg valid.1.2)
    have scope : Script.ScopedContext n ((A.instantiate i).neg :: Γ) :=
      sc.cons (Formula.scoped_instantiate body valid.1.1)
    obtain ⟨t,ht,cov,sub⟩ := ih valid.2 scope
    rw [target_cons, tr_neg, tr_inst] at ht cov sub
    refine ⟨.instanceAt (tr templates A) i t, ?_, cov, ?_⟩
    · simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq, containsAt_iff]
      exact ⟨⟨valid.1.1,tr_mem valid.1.2⟩,ht⟩
    refine finish sub (instance_action templates r e a n Γ A d _ i) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      unpair_pair, bind, Option.bind_some, test_some, valid.1.1, valid.1.2, and_self]
  | doubleNeg A d ih =>
    have valid := ok
    simp only [Script.check, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨t,ht,cov,sub⟩ := ih valid.2 (sc.cons (sc A.neg.neg valid.1))
    rw [target_cons] at ht cov sub
    refine ⟨.doubleNeg (tr templates A) t, ?_, cov, ?_⟩
    · rw [Tree.check, Bool.and_eq_true, containsAt_iff]
      exact ⟨tr_mem valid.1,ht⟩
    refine finish sub (double_action templates r e a n Γ A d _) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      unpair_pair, bind, Option.bind_some, test_some, valid.1, and_self]
  | cut A l u ih jh =>
    have valid := ok
    simp only [Script.check, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨ltree,hl,cl,left⟩ := ih valid.1.2 (sc.cons valid.1.1)
    obtain ⟨rtree,hright,cr,right⟩ := jh valid.2 (sc.cons valid.1.1)
    rw [target_cons] at hl hright cl cr left right
    rw [tr_neg] at hright cr right
    refine ⟨.cut (tr templates A) ltree rtree, ?_, Internal.Stock.both cl cr rfl, ?_⟩
    · simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨F.embed_fits (templates.preservesScope valid.1.1) 0,hl⟩,hright⟩
    refine finish (left.append right) (cut_action templates r e a n Γ A l u _ _) ?_
    simp only [Script.code, ScriptStack.expand_node, ScriptStack.expandAt, Formula.decode_code,
      unpair_pair, bind, Option.bind_some, test_some, valid.1.1, List.cons_append, List.nil_append,
      and_self]

def builder (e sep rep : Program 2) :=
  combine templates reflexivity e (axiomsP sep rep)

variable {e sep rep : Program 2}

theorem compile_covered (he : ReplaceOK e) (hs : SchemaOK .separation sep)
    (hr : SchemaOK .replacement rep) {p : Nat}
    (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1) :
    ∃ t : Tree, t.check 0 0 [] = true ∧
      Internal.Stock.SupportedTree t [] ∧
      (ScriptStack.compiler (builder e sep rep)).eval (Fin.cases p Fin.elim0) = address t [] := by
  obtain ⟨d,rfl,checked⟩ := (Program.eval_refuteZF_iff p).mp ok
  obtain ⟨t,ht,cov,h⟩ := checked_assembly refl_ok he (ax_ok hs hr) d
    (n := 0) (Γ := []) checked (by simp [Script.ScopedContext])
  exact ⟨t,ht,cov,ScriptStack.eval_compiler _ _ _ h⟩

theorem compile_checked (he : ReplaceOK e) (hs : SchemaOK .separation sep)
    (hr : SchemaOK .replacement rep) {p : Nat}
    (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1) :
    ∃ t : Tree, t.check 0 0 [] = true ∧
      (ScriptStack.compiler (builder e sep rep)).eval (Fin.cases p Fin.elim0) = address t [] := by
  obtain ⟨t,ht,_,h⟩ := compile_covered he hs hr ok
  exact ⟨t,ht,h⟩

theorem compiler_prefix (he : ReplaceOK e) (hs : SchemaOK .separation sep)
    (hr : SchemaOK .replacement rep) {p : Nat}
    (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1) (i : Nat) :
    let c := builder e sep rep
    let n := (budgetWith c).eval (Fin.cases p Fin.elim0)
    boardMoves.legal.eval (two n ((history .nodeCode (strategyWith c)).eval (three i n p))) = 1 := by
  obtain ⟨t,ht,h⟩ := compile_checked he hs hr ok
  have h' := normalize_correct h
  dsimp only
  rw [budgetWith, compileWith, eval_budgetTree h', legal_correct]
  exact checked_prefix ht h' (Nat.le_refl _) i

end TimeTravelZF.Aux.Replay.Numeric.Source
