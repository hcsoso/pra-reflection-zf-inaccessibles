import TimeTravelZF.MatrixEvaluation

/-! The replace rule supplies a formula with a single open slot. The matrix
program builds a proof using exactly the three hypotheses of the rule.
A final weakening embeds that proof into the current sequent. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation Matrix

def replaceWith (transform inst : Program 2) (ctxF : Program 1) :=
  let i := leftCode.apply₁ (.proj 0 : Program 2)
  let q := rightCode.apply₁ (.proj 0 : Program 2)
  let j := leftCode.apply₁ q
  let b := rightCode.apply₁ q
  let ab := pairCode.apply₂ (inst.apply₂ b i) (inst.apply₂ b j)
  weakenP (transform.apply₂ ab (pairCode.apply₂ i j)) (ctxF.apply₁ (.proj 1))

theorem replaceWith_ok {transform inst : Program 2} {ctxF : Program 1}
    (hi : ∀ A : Formula, ∀ j, inst.eval (two A.code j) = (A.instantiate j).code)
    (hg : ∀ Γ, ctxF.eval (Fin.cases (contextCode Γ) Fin.elim0) =
      listCode formulaCode (target templates Γ))
    (hm : ∀ {n x y A B}, Match n x y A B →
      Realizes (transform.eval (two (pair A.code B.code) (pair x y))) n (ctx3 x y A B)) :
    ReplaceOK (replaceWith transform inst ctxF) := by
  intro n Γ i j B ok sc
  simp only [Script.check, decide_eq_true_eq] at ok
  obtain ⟨scope,eq,pos,neg⟩ := ok
  obtain ⟨li,lj⟩ := (Formula.scoped_eq _ _ _).mp (sc _ eq)
  unfold replaceWith
  refine import_ok (Δ := ctx3 i j (B.instantiate i) (B.instantiate j)) ?_ ?_ ?_
  · rw [app₁, project, last₂, hg]
  · simp only [app₁, app₂, project, first₂, eval_leftCode, eval_rightCode, unpair_pair,
      eval_pairCode, hi]
    exact hm (instances B scope li lj)
  · intro X h
    simp only [ctx3, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact tr_mem eq
    · exact tr_mem pos
    · exact tr_mem neg

def substitution := replaceWith matrixP formulaInstantiate (ctx templates)

theorem replace_ok : ReplaceOK substitution :=
  replaceWith_ok eval_formulaInstantiate (eval_ctx templates) eval_matrixP

theorem schema_prefix {sep rep : Program 2} (hs : SchemaOK .separation sep)
    (hr : SchemaOK .replacement rep) {p : Nat}
    (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1) (i : Nat) :
    let c := builder substitution sep rep
    let n := (budgetWith c).eval (Fin.cases p Fin.elim0)
    boardMoves.legal.eval (two n ((history .nodeCode (strategyWith c)).eval (three i n p))) = 1 :=
  compiler_prefix replace_ok hs hr ok i

end TimeTravelZF.Aux.Replay.Numeric.Source
