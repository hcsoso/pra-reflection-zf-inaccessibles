import TimeTravelZF.FixedAddress

/-! Closed subproofs are independent of the input. The outer weakening
and the instantiation of the diagonal clause depend on the actual
context and index. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation

def weakenP (child g : Program 2) :=
  let contextOf := rightCode.apply₁ (rightCode.apply₁ (tagP child))
  cellP 1 (fixed 1 contextOf) g child (constNat 2 0)

theorem eval_weakenP (child g : Program 2) (ρ : Fin 2 → Nat)
    {t : Tree} {Δ Γ : Ctx} (hc : child.eval ρ = address t Δ)
    (hg : g.eval ρ = listCode formulaCode Γ) :
    (weakenP child g).eval ρ = address (.keep Δ t) Γ := by
  have eq : (unpair (unpair (tag (address t Δ))).2).2 = listCode formulaCode Δ :=
    context_address t Δ
  simp only [weakenP, eval_cellP, fixed, app₂, app₁, eval_nodeCode, eval_constNat, hc, hg,
    eval_rightCode, eval_tagP, eq, address, instruction]

def global (T : ObjectTranslation) := (ctx T).apply₁ (.proj 1 : Program 2)

theorem eval_global (T : ObjectTranslation) (Γ : Context) (p : Nat) :
    (global T).eval (two p (contextCode Γ)) = listCode formulaCode (target T Γ) := by
  rw [global, app₁, project, last₂, eval_ctx]

def useClosed {A : F} (d : Closed A) := weakenP (Quote.addr d.proof [A]) (global templates)

theorem eval_useClosed {A : F} (d : Closed A) (p : Nat) (Γ : Context) :
    (useClosed d).eval (two p (contextCode Γ)) = address d.use (target templates Γ) :=
  eval_weakenP _ _ _ (Quote.eval_addr _ _ _) (eval_global templates Γ p)

def diagonalP (f : Program 1) : Program 2 :=
  f.apply₁ (fixed 0 (pairCode.apply₂ (.proj 0) (.proj 0)))

theorem eval_diagonalP (f : Program 1) (i g : Nat) :
    (diagonalP f).eval (two i g) = f.eval (Fin.cases (Formula.eq i i).code Fin.elim0) := by
  simp only [diagonalP, fixed, app₁, app₂, project, first₂, eval_constNat,
    eval_nodeCode, eval_pairCode, Formula.code]

private def reflRight (i a d g : Program 2) :=
  let fail := fixed 10 a
  let next := nodeCode.apply₂ (fixed 8 fail) g
  let target := fixed 8 d
  let last := clashP target (nodeCode.apply₂ (fixed 8 target) next)
  cellP 1 (fixed 7 (pairCode.apply₂ a i)) next last (constNat 2 0)

private theorem eval_reflRight (i a d g : Program 2) (ρ : Fin 2 → Nat)
    {j : Nat} {Γ : Ctx} (hi : i.eval ρ = j) (ha : a.eval ρ = formulaCode (diagonal 0).neg)
    (hd : d.eval ρ = formulaCode (diagonal j)) (hg : g.eval ρ = listCode formulaCode Γ) :
    (reflRight i a d g).eval ρ = address
      (.instanceAt (diagonal 0).neg j (.clash (diagonal j).neg)) (failure.neg :: Γ) := by
  have inst : (diagonal 0).neg.inst j = (diagonal j).neg := congrArg F.neg (diagonal_inst j)
  simp only [reflRight, clashP, eval_cellP, fixed, app₂, eval_constNat, eval_nodeCode,
    eval_pairCode, hi, ha, hd, hg, address, instruction, listCode_cons, inst, failure, formulaCode]

def reflWith (i a d g child : Program 2) :=
  let bad := fixed 10 a
  let left := weakenP child (nodeCode.apply₂ bad g)
  cutP bad g left (reflRight i a d g)

theorem eval_reflWith (i a d g child : Program 2) (ρ : Fin 2 → Nat)
    {j : Nat} {Γ : Ctx} (hi : i.eval ρ = j) (ha : a.eval ρ = formulaCode (diagonal 0).neg)
    (hd : d.eval ρ = formulaCode (diagonal j)) (hg : g.eval ρ = listCode formulaCode Γ)
    (hc : child.eval ρ = address diagonalLeaf.proof [failure]) :
    (reflWith i a d g child).eval ρ = address (reflTree j) Γ := by
  have bad : (fixed 10 a).eval ρ = formulaCode failure := by
    rw [fixed, app₂, eval_constNat, ha, eval_nodeCode]
    rfl
  have grow : (nodeCode.apply₂ (fixed 10 a) g).eval ρ =
      listCode formulaCode (failure :: Γ) := by
    rw [app₂, bad, hg, eval_nodeCode, listCode_cons]
  rw [reflWith, cutP, eval_cellP, eval_weakenP _ _ _ hc grow, eval_reflRight _ _ _ _ _ hi ha hd hg,
    hg, fixed, app₂, eval_constNat, bad, eval_nodeCode]
  rfl

def reflexivity := reflWith (.proj 0) (Quote.form (diagonal 0).neg)
    (diagonalP (render templates)) (global templates) (Quote.addr diagonalLeaf.proof [failure])

theorem eval_reflexivity (i : Nat) (Γ : Context) :
    reflexivity.eval (two i (contextCode Γ)) = address (reflTree i) (target templates Γ) :=
  eval_reflWith _ _ _ _ _ _ rfl (Quote.eval_form _ _)
    ((eval_diagonalP _ _ _).trans (eval_render templates (.eq i i)))
    (eval_global _ _ _) (Quote.eval_addr _ _ _)

end TimeTravelZF.Aux.Replay.Numeric.Source
