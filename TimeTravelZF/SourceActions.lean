import TimeTravelZF.SourceStack

/-! The local equation leaves every older address in place. The proof
of assembly can therefore use the same equation at any stack depth. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source
open Arithmetic Arithmetic.Program Coding Stopping Lowering
open ZF (Script Formula Context contextCode)

def Produces (f : Program 2) (d : Script) (n : Nat) (Γ : Context) (xs : List Nat) (v : Nat) :=
  ∀ rest : List Nat, ZF.ScriptStack.action f ⟨d.code,n,Γ⟩ (listCode id (xs ++ rest)) =
    listCode id (v :: rest)

private theorem byBranch (ps : List (Program 2)) (d : Script) (n : Nat) (Γ : Context)
    (xs : List Nat) (v : Nat) {k p : Nat} {f : Program 2}
    (code : d.code = node k p) (choice : ps[k]? = some f)
    (run : ∀ rest : Nat, f.eval (input k p n (contextCode Γ)
      (xs.foldr node rest)) = node v rest) :
    Produces (which ps) d n Γ xs v := by
  intro rest
  have stack (ys : List Nat) : listCode id (ys ++ rest) = ys.foldr node (listCode id rest) := by
    induction ys <;> simp [*]
  rw [stack, listCode_cons, ZF.ScriptStack.action, ZF.ScriptStack.frameCode, code]
  exact (eval_which choice p n _ _).trans (run _)

variable (T : ZF.ObjectTranslation) (r e a : Program 2) (n : Nat) (Γ : Context)
    (A B : Formula) (d h : Script) (l u : Tree)

def tr (T : ZF.ObjectTranslation) (A : Formula) := F.embed (T.translate A)

theorem clash_action :
    Produces (combine T r e a) (.clash A) n Γ []
      (address (.clash (tr T A)) (target T Γ)) := by
  refine byBranch _ _ _ _ _ _ (k := 0) (p := A.code) (f := leafP (clash T)) rfl rfl ?_
  intro s
  rw [List.foldr_nil, eval_leafP, eval_clash]
  rfl

theorem refl_action (i : Nat) :
    Produces (combine T r e a) (.refl i) n Γ [] (r.eval (two i (contextCode Γ))) := by
  refine byBranch _ _ _ _ _ _ (k := 1) (p := i) (f := leafP r) rfl rfl ?_
  exact fun s => eval_leafP _ _ _ _ s r

theorem replace_action (i j : Nat) :
    Produces (combine T r e a) (.replace i j B) n Γ []
      (e.eval (two (pair i (pair j B.code)) (contextCode Γ))) := by
  refine byBranch _ _ _ _ _ _ (k := 2) (p := pair i (pair j B.code)) (f := leafP e) rfl rfl ?_
  exact fun s => eval_leafP _ _ _ _ s e

theorem ax_action (I : ZF.AxiomInstance) :
    Produces (combine T r e a) (.ax I) n Γ [] (a.eval (two I.code (contextCode Γ))) := by
  refine byBranch _ _ _ _ _ _ (k := 3) (p := I.code) (f := leafP a) rfl rfl ?_
  exact fun s => eval_leafP _ _ _ _ s a

theorem arbitrary_action :
    let g := target T Γ
    Produces (combine T r e a) (.arbitrary d) n Γ [address l (g.map F.lift)]
      (address (freshTree g l) g) := by
  refine byBranch _ _ _ _ _ _ (k := 4) (p := d.code) (f := freshP (ctx T) freshCell) rfl rfl ?_
  intro s
  rw [List.foldr_cons, List.foldr_nil, eval_freshP, eval_ctx, eval_freshCell]

theorem unpack_action :
    let g := target T Γ
    Produces (combine T r e a) (.unpack A B d) n Γ [address l (tr T A :: tr T B :: g)]
      (address (.unpack (tr T A) (tr T B) l) g) := by
  refine byBranch _ _ _ _ _ _ (k := 5) (p := pair A.code (pair B.code d.code))
    (f := oneP (binary T 1 3) argsP single) rfl rfl ?_
  intro s
  simp only [List.foldr_cons, List.foldr_nil, eval_oneP, eval_argsP, eval_single, tr, eval_unpack]

theorem split_action :
    let g := target T Γ
    Produces (combine T r e a) (.split A B d h) n Γ
      [address l ((tr T A).neg :: g), address u ((tr T B).neg :: g)]
      (address (.split (tr T A) (tr T B) l u) g) := by
  refine byBranch _ _ _ _ _ _ (k := 6) (p := pair A.code (pair B.code (pair d.code h.code)))
    (f := twoP (binary T 2 4) argsP) rfl rfl ?_
  intro s
  simp only [List.foldr_cons, List.foldr_nil, eval_twoP, eval_argsP, tr, eval_split]

theorem witness_action :
    let g := target T Γ
    Produces (combine T r e a) (.witness A d) n Γ [address l (tr T A :: g.map F.lift)]
      (address (.witness (tr T A) l) g) := by
  refine byBranch _ _ _ _ _ _ (k := 7) (p := pair A.code d.code)
    (f := oneP (unary T 6) headP firstP) rfl rfl ?_
  intro s
  simp only [List.foldr_cons, List.foldr_nil, eval_oneP, eval_headP, eval_firstP, tr, eval_witness]

theorem instance_action (i : Nat) :
    let g := target T Γ
    Produces (combine T r e a) (.instanceAt A i d) n Γ
      [address l (((tr T A).inst i).neg :: g)] (address (.instanceAt (tr T A) i l) g) := by
  refine byBranch _ _ _ _ _ _ (k := 8) (p := pair A.code (pair i d.code))
    (f := oneP (instanceP T) argsP firstP) rfl rfl ?_
  intro s
  simp only [List.foldr_cons, List.foldr_nil, eval_oneP, eval_argsP, eval_firstP, tr, eval_instanceP]

theorem double_action :
    let g := target T Γ
    Produces (combine T r e a) (.doubleNeg A d) n Γ [address l (tr T A :: g)]
      (address (.doubleNeg (tr T A) l) g) := by
  refine byBranch _ _ _ _ _ _ (k := 9) (p := pair A.code d.code)
    (f := oneP (unary T 5) headP firstP) rfl rfl ?_
  intro s
  simp only [List.foldr_cons, List.foldr_nil, eval_oneP, eval_headP, eval_firstP, tr, eval_doubleNeg]

theorem cut_action :
    let g := target T Γ
    Produces (combine T r e a) (.cut A d h) n Γ
      [address l (tr T A :: g),address u ((tr T A).neg :: g)] (address (.cut (tr T A) l u) g) := by
  refine byBranch _ _ _ _ _ _ (k := 10) (p := pair A.code (pair d.code h.code))
    (f := twoP (cut T) headP) rfl rfl ?_
  intro s
  simp only [List.foldr_cons, List.foldr_nil, eval_twoP, eval_headP, tr, eval_cut]

end TimeTravelZF.Aux.Replay.Numeric.Source
