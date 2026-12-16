import TimeTravelZF.AddressStrategy
import TimeTravelZF.FixedZF

/-! The source compiler first translates both arguments of each atomic
formula simultaneously. Successive instantiations would incorrectly
rewrite the first argument when the two slots coincide. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF.Bisimulation

def substitutePair : Program 2 :=
  let i : Program 2 := .proj 0
  let p : Program 2 := .proj 1
  ifZero.apply₃ i (leftCode.apply₁ p)
    (ifLt i (constNat 2 2) (rightCode.apply₁ p) (sub.apply₂ i (constNat 2 2)))

theorem eval_substitutePair (i j k : Nat) :
    substitutePair.eval (two k (pair i j)) = ZF.push i (ZF.push j id) k := by
  simp only [substitutePair, app₁, app₂, app₃, project, first₂, last₂, eval_ifZero,
    eval_leftCode, eval_rightCode, unpair_pair, eval_ifLt, eval_constNat, eval_sub]
  match k with
  | 0 | 1 => rfl
  | k+2 =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
    rfl

def atomP (A : ZF.Formula) : Program 1 :=
  (formulaRename substitutePair).apply₂ (fixedZF 1 A) (.proj 0)

theorem eval_atomP (A : ZF.Formula) (i j : Nat) :
    (atomP A).eval (Fin.cases (pair i j) Fin.elim0) =
      (ZF.ObjectTranslation.atom A i j).code := by
  rw [atomP, app₂, eval_fixedZF]
  change (formulaRename substitutePair).eval (two A.code (pair i j)) = _
  rw [eval_formulaRename, show (fun k => substitutePair.eval (two k (pair i j))) =
    ZF.push i (ZF.push j id) from funext (eval_substitutePair i j)]
  rfl

private def translateStep (eqP memP : Program 1) : Program 2 :=
  let i : Program 2 := .proj 0
  let t := tagP i
  let p := bodyP i
  let get := fun a => readTable.apply₃ i (.proj 1) a
  ifLt t (constNat 2 1) (eqP.apply₁ p)
    (ifLt t (constNat 2 2) (memP.apply₁ p)
      (nodeCode.apply₂ t (ifLt t (constNat 2 3) (get p)
        (ifLt t (constNat 2 4)
          (pairCode.apply₂ (get (leftCode.apply₁ p)) (get (rightCode.apply₁ p))) (get p)))))

def translateWith (eqP memP : Program 1) := course (translateStep eqP memP)

private theorem translate_node (e m : Program 1) (t p : Nat) :
    (translateWith e m).eval (Fin.cases (node t p) Fin.elim0) =
    let get := fun v => (translateWith e m).eval (Fin.cases v Fin.elim0)
    if t < 1 then e.eval (Fin.cases p Fin.elim0)
    else if t < 2 then m.eval (Fin.cases p Fin.elim0)
    else node t (if t < 3 then get p else if t < 4 then
      pair (get (unpair p).1) (get (unpair p).2) else get p) := by
  have hp := right_lt_node t p
  have ha := Nat.lt_of_le_of_lt (unpair_fst_le p) hp
  have hb := Nat.lt_of_le_of_lt (unpair_snd_le p) hp
  unfold translateWith
  rw [eval_course]
  conv => lhs; arg 1; unfold translateStep
  simp only [app₁, app₂, app₃, project, first₂, last₂, eval_tagP, tag_node, eval_bodyP,
    body_node, eval_ifLt, eval_constNat, eval_leftCode, eval_rightCode,
    eval_pairCode, eval_nodeCode, eval_readTable (translateStep e m) hp,
    eval_readTable (translateStep e m) ha, eval_readTable (translateStep e m) hb]

def translate (T : ZF.ObjectTranslation) :=
  translateWith (atomP T.equality) (atomP T.membership)

theorem eval_translate (T : ZF.ObjectTranslation) (A : ZF.Formula) :
    (translate T).eval (Fin.cases A.code Fin.elim0) = (T.translate A).code := by
  unfold translate
  induction A <;> simp [ZF.Formula.code, ZF.ObjectTranslation.translate, translate_node,
    unpair_pair, eval_atomP, *]

def render (T : ZF.ObjectTranslation) := TriggerKeys.embedCode.apply₁ (translate T)

theorem eval_render (T : ZF.ObjectTranslation) (A : ZF.Formula) :
    (render T).eval (Fin.cases A.code Fin.elim0) = formulaCode (F.embed (T.translate A)) := by
  rw [render, app₁, eval_translate, TriggerKeys.eval_embedCode]

def contextStep (f : Program 1) : Program 3 :=
  nodeCode.apply₂ (f.apply₁ (.proj 0)) (.proj 1)

def ctx (T : ZF.ObjectTranslation) : Program 1 :=
  (Lists.fold (.zero 1) (contextStep (render T))).apply₂ (.proj 0) (.zero 1)

def target (T : ZF.ObjectTranslation) (Γ : ZF.Context) := (Γ.map T.translate).map F.embed

theorem eval_ctx (T : ZF.ObjectTranslation) (Γ : ZF.Context) :
    (ctx T).eval (Fin.cases (ZF.contextCode Γ) Fin.elim0) =
      listCode formulaCode (target T Γ) := by
  let f := Lists.fold (.zero 1) (contextStep (render T))
  change f.eval (two (ZF.contextCode Γ) 0) = _
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    unfold f at ih ⊢
    rw [ZF.contextCode_cons, Lists.fold_cons, ih]
    simp only [contextStep, app₁, app₂, project, first₃, second₃, eval_render,
      eval_nodeCode, target, List.map_cons, listCode_cons]

end TimeTravelZF.Aux.Replay.Numeric.Source
