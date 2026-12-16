import TimeTravelZF.SourceFormula

/-! Construct the address of a logical rule from the original ZF
context and the already constructed addresses of its children. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source
open Arithmetic Arithmetic.Program Coding Stopping Lowering

def clash (T : ZF.ObjectTranslation) : Program 2 :=
  clashP ((render T).apply₁ (.proj 0)) ((ctx T).apply₁ (.proj 1))

def cut (T : ZF.ObjectTranslation) : Program 3 :=
  let lr : Program 3 := .proj 2
  cutP ((render T).apply₁ (.proj 0)) ((ctx T).apply₁ (.proj 1))
    (leftCode.apply₁ lr) (rightCode.apply₁ lr)

def unary (T : ZF.ObjectTranslation) (k : Nat) : Program 3 :=
  cellP 1 (fixed k ((render T).apply₁ (.proj 0))) ((ctx T).apply₁ (.proj 1))
    (.proj 2) (constNat 3 0)

def binary (T : ZF.ObjectTranslation) (shape k : Nat) : Program 3 :=
  let f := render T
  let a := f.apply₁ (leftCode.apply₁ (.proj 0 : Program 3))
  let b := f.apply₁ (rightCode.apply₁ (.proj 0 : Program 3))
  cellP shape (fixed k (pairCode.apply₂ a b)) ((ctx T).apply₁ (.proj 1))
    (leftCode.apply₁ (.proj 2)) (rightCode.apply₁ (.proj 2))

variable (T : ZF.ObjectTranslation) (Γ : ZF.Context) (A B : ZF.Formula) (l r : Tree)

theorem eval_clash :
    (clash T).eval (two A.code (ZF.contextCode Γ)) =
      address (.clash (F.embed (T.translate A))) (target T Γ) := by
  simp only [clash, clashP, eval_cellP, fixed, app₁, app₂, project, first₂, last₂,
    eval_nodeCode, eval_constNat, eval_render, eval_ctx, address, instruction]

theorem eval_cut :
    let a := F.embed (T.translate A)
    let g := target T Γ
    (cut T).eval (three A.code (ZF.contextCode Γ)
      (pair (address l (a :: g)) (address r (a.neg :: g)))) = address (.cut a l r) g := by
  simp only [cut, cutP, eval_cellP, fixed, app₁, app₂, project, first₃, second₃, last₃,
    eval_nodeCode, eval_constNat, eval_render, eval_ctx, address, instruction,
    eval_leftCode, eval_rightCode, unpair_pair]

theorem eval_unary (k child : Nat) :
    (unary T k).eval (three A.code (ZF.contextCode Γ) child) =
      cell 1 (node k (formulaCode (F.embed (T.translate A))))
        (listCode formulaCode (target T Γ)) child 0 := by
  simp only [unary, eval_cellP, fixed, app₁, app₂, project, first₃, second₃, last₃,
    eval_nodeCode, eval_constNat, eval_render, eval_ctx]

theorem eval_doubleNeg :
    let a := F.embed (T.translate A)
    let g := target T Γ
    (unary T 5).eval (three A.code (ZF.contextCode Γ) (address l (a :: g))) =
      address (.doubleNeg a l) g := by
  simp only [eval_unary, address, instruction]

theorem eval_witness :
    let a := F.embed (T.translate A)
    let g := target T Γ
    (unary T 6).eval (three A.code (ZF.contextCode Γ) (address l (a :: g.map F.lift))) =
      address (.witness a l) g := by
  simp only [eval_unary, address, instruction]

theorem eval_binary (shape k x y : Nat) :
    (binary T shape k).eval (three (pair A.code B.code) (ZF.contextCode Γ) (pair x y)) =
      cell shape (node k (pair (formulaCode (F.embed (T.translate A)))
        (formulaCode (F.embed (T.translate B))))) (listCode formulaCode (target T Γ)) x y := by
  simp only [binary, eval_cellP, fixed, app₁, app₂, project, first₃, second₃, last₃,
    eval_nodeCode, eval_constNat, eval_render, eval_ctx, eval_pairCode, eval_leftCode,
    eval_rightCode, unpair_pair]

theorem eval_unpack :
    let a := F.embed (T.translate A)
    let b := F.embed (T.translate B)
    let g := target T Γ
    (binary T 1 3).eval (three (pair A.code B.code) (ZF.contextCode Γ)
      (pair (address l (a :: b :: g)) 0)) = address (.unpack a b l) g := by
  simp only [eval_binary, address, instruction]

theorem eval_split :
    let a := F.embed (T.translate A)
    let b := F.embed (T.translate B)
    let g := target T Γ
    (binary T 2 4).eval (three (pair A.code B.code) (ZF.contextCode Γ)
      (pair (address l (a.neg :: g)) (address r (b.neg :: g)))) = address (.split a b l r) g := by
  simp only [eval_binary, address, instruction]

def instanceP (T : ZF.ObjectTranslation) : Program 3 :=
  let p : Program 3 := .proj 0
  let a := (render T).apply₁ (leftCode.apply₁ p)
  let op := fixed 7 (pairCode.apply₂ a (rightCode.apply₁ p))
  cellP 1 op ((ctx T).apply₁ (.proj 1)) (.proj 2) (constNat 3 0)

theorem eval_instanceP (i : Nat) :
    let a := F.embed (T.translate A)
    let g := target T Γ
    (instanceP T).eval (three (pair A.code i) (ZF.contextCode Γ)
      (address l ((a.inst i).neg :: g))) = address (.instanceAt a i l) g := by
  simp only [instanceP, eval_cellP, fixed, app₁, app₂, project, first₃, second₃, last₃,
    eval_nodeCode, eval_constNat, eval_render, eval_ctx, eval_pairCode, eval_leftCode,
    eval_rightCode, unpair_pair, address, instruction]

end TimeTravelZF.Aux.Replay.Numeric.Source
