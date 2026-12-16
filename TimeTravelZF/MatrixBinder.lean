import TimeTravelZF.MatrixLogic

/-! Use the witness from the positive existential as slot zero on
the negative side. Lifting the old denial and then reopening it at
zero recovers the original body, including all its inner binders. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Matrix
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation Clause

variable {n x y : Nat} {A B : Formula} {ρ : Fin 2 → Nat} {a g l : Program 2}

theorem lift_ctx (x y : Nat) (A B : Formula) :
    (ctx3 x y A B).map F.lift = ctx3 (x+1) (y+1) A.lift B.lift := by
  change (target templates [.eq x y, A, B.neg]).map F.lift =
    target templates (([.eq x y,A,B.neg] : Context).map Formula.lift)
  exact (target_lift templates _).symm

theorem reopen (B : Formula) : (image (B.rename (up Nat.succ))).inst 0 = image B := by
  have eq : push 0 id ∘ up Nat.succ = id := by funext i; cases i <;> rfl
  rw [image, ← tr_inst, Formula.instantiate, Formula.rename_comp, eq, Formula.rename_id]

def witnessP (p ctxP child : Program 2) :=
  cellP 1 (fixed 6 p) ctxP child (constNat 2 0)

theorem witness_ok {Γ : Ctx} {X : F} (ha : a.eval ρ = formulaCode X)
    (hg : g.eval ρ = listCode formulaCode Γ) (h : X.ex ∈ Γ)
    (prev : Realizes (l.eval ρ) (n+1) (X :: Γ.map F.lift)) :
    Realizes ((witnessP a g l).eval ρ) n Γ := by
  obtain ⟨t,ht,cov,eq⟩ := prev
  refine ⟨.witness X t,?_,cov,?_⟩
  · rw [Tree.check, Bool.and_eq_true, containsAt_iff]
    exact ⟨h,ht⟩
  · simp only [witnessP, eval_cellP, fixed, app₂, eval_constNat, ha,
      eval_nodeCode, hg, eq, address, instruction]

def bindWith (a shifted b g lifted l : Program 2) :=
  let grew := cons a lifted
  let sub := weakenP l (extend b grew)
  witnessP a g (openP shifted (constNat 2 0) grew sub)

theorem bind_ok {shifted b lifted : Program 2}
    (ha : a.eval ρ = formulaCode (image A))
    (hs : shifted.eval ρ = formulaCode (image (B.rename (up Nat.succ))))
    (hb : b.eval ρ = formulaCode (image B))
    (hg : g.eval ρ = listCode formulaCode (ctx3 x y A.ex B.ex))
    (hl : lifted.eval ρ = listCode formulaCode ((ctx3 x y A.ex B.ex).map F.lift))
    (prev : Realizes (l.eval ρ) (n+1) (ctx3 (x+1) (y+1) A B)) :
    Realizes ((bindWith a shifted b g lifted l).eval ρ) n (ctx3 x y A.ex B.ex) := by
  have grew := cons_ok ha hl
  unfold bindWith
  refine witness_ok ha hg (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (open_ok hs (eval_constNat 0 ρ) grew (Nat.succ_pos _) ?_ ?_)
  · rw [lift_ctx]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · rw [reopen]
    refine import_ok (extended hb grew) prev ?_
    rw [lift_ctx]
    simp only [ctx3, List.mem_cons, List.not_mem_nil, or_false]
    grind

def liftedProblem : Program 2 :=
  let inc := fun v : Program 2 => succ.apply₁ v
  let args := pairCode.apply₂ (inc (leftCode.apply₁ source)) (inc (rightCode.apply₁ source))
  pairCode.apply₂ args (pairCode.apply₂ (formulaLift.apply₁ first) (formulaLift.apply₁ second))

theorem eval_liftedProblem (x y : Nat) (A B : Formula) (s : Nat) :
    liftedProblem.eval (two (problem x y A B) s) = problem (x+1) (y+1) A.lift B.lift := by
  have inc (p : Nat) : succ.eval (Fin.cases p Fin.elim0) = p+1 := rfl
  have eq : source.eval (two (problem x y A B) s) = pair x y := by
    rw [source, app₁, project, first₂, problem, eval_leftCode, unpair_pair]
  simp only [liftedProblem, app₁, app₂, eq, eval_first, eval_second, eval_leftCode,
    eval_rightCode, unpair_pair, inc, eval_formulaLift, eval_pairCode]
  rfl

def binder := bindWith (renderP (bodyP first)) (renderP (bodyP (formulaLift.apply₁ second)))
  (renderP (bodyP second)) ctxP (ctxP.apply₂ liftedProblem child) child

theorem binder_ok {s : Nat} (prev : Realizes s (n+1) (ctx3 (x+1) (y+1) A B)) :
    Realizes (binder.eval (two (problem x y A.ex B.ex) s)) n (ctx3 x y A.ex B.ex) := by
  let ρ := two (problem x y A.ex B.ex) s
  have fst : (bodyP first).eval ρ = A.code := by
    rw [eval_bodyP, eval_first, Formula.code, body_node]
  have snd : (bodyP second).eval ρ = B.code := by
    rw [eval_bodyP, eval_second, Formula.code, body_node]
  have shifted : (bodyP (formulaLift.apply₁ second)).eval ρ = (B.rename (up Nat.succ)).code := by
    rw [eval_bodyP, app₁, eval_second, eval_formulaLift, Formula.lift, Formula.rename,
      Formula.code, body_node]
  unfold binder
  refine bind_ok (rendered fst) (rendered shifted) (rendered snd)
    (eval_ctxP _ _ _ _ _) ?_ prev
  rw [app₂, eval_liftedProblem, eval_ctxP, lift_ctx]

end TimeTravelZF.Aux.Replay.Numeric.Source.Matrix
