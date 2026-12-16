import TimeTravelZF.MatrixCases

/-! Only the selected children of a conjunction are needed in each
premise. At a negation the one child runs in the opposite direction. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Matrix
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation Clause

variable {ρ : Fin 2 → Nat} {n x y : Nat} {Γ Δ : Ctx} {A B C D : Formula}
  {a b g l r : Program 2}

theorem import_ok (hg : g.eval ρ = listCode formulaCode Γ)
    (h : Realizes (l.eval ρ) n Δ) (sub : ∀ X ∈ Δ, X ∈ Γ) :
    Realizes ((weakenP l g).eval ρ) n Γ := by
  obtain ⟨t,ht,cov,e⟩ := h
  refine ⟨.keep Δ t,?_,cov,eval_weakenP _ _ _ e hg⟩
  rw [Tree.check, Bool.and_eq_true, selectable_iff]
  exact ⟨sub,ht⟩

theorem cons_ok {X : F} (ha : a.eval ρ = formulaCode X)
    (hg : g.eval ρ = listCode formulaCode Γ) :
    (cons a g).eval ρ = listCode formulaCode (X :: Γ) := by
  rw [cons, app₂, ha, hg, eval_nodeCode, listCode_cons]

def flipP (a g l : Program 2) :=
  cellP 1 (fixed 5 a) g (weakenP l (cons a g)) (constNat 2 0)

theorem flip_ok {X : F} (ha : a.eval ρ = formulaCode X)
    (hg : g.eval ρ = listCode formulaCode Γ) (h : X.neg.neg ∈ Γ)
    (prev : Realizes (l.eval ρ) n Δ) (sub : ∀ Y ∈ Δ, Y ∈ X :: Γ) :
    Realizes ((flipP a g l).eval ρ) n Γ := by
  obtain ⟨t,ht,cov,eq⟩ := import_ok (cons_ok ha hg) prev sub
  refine ⟨.doubleNeg X t,?_,cov,?_⟩
  · rw [Tree.check, Bool.and_eq_true, containsAt_iff]
    exact ⟨h,ht⟩
  · rw [flipP, eval_cellP, fixed, app₂, eval_constNat, ha, eval_nodeCode, hg, eq, eval_constNat]
    rfl

def negative := flipP (renderP (bodyP second)) ctxP child

theorem negative_ok {s : Nat} (prev : Realizes s n (ctx3 x y B A)) :
    Realizes (negative.eval (two (problem x y A.neg B.neg) s)) n (ctx3 x y A.neg B.neg) := by
  have hb : (bodyP second).eval (two (problem x y A.neg B.neg) s) = B.code := by
    rw [eval_bodyP, eval_second, Formula.code, body_node]
  refine flip_ok (rendered hb) (eval_ctxP _ _ _ _ _) ?_ (l := child) prev ?_
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · change ∀ Y ∈ [sameAt x y, image B, (image A).neg],
      Y ∈ [image B,sameAt x y,(image A).neg,(image B).neg.neg]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    grind

def unpackP (a b g l : Program 2) :=
  cellP 1 (fixed 3 (pairCode.apply₂ a b)) g l (constNat 2 0)

theorem unpack_ok {X Y : F} (ha : a.eval ρ = formulaCode X) (hb : b.eval ρ = formulaCode Y)
    (hg : g.eval ρ = listCode formulaCode Γ) (h : F.conj X Y ∈ Γ)
    (prev : Realizes (l.eval ρ) n (X :: Y :: Γ)) :
    Realizes ((unpackP a b g l).eval ρ) n Γ := by
  obtain ⟨t,ht,cov,eq⟩ := prev
  refine ⟨.unpack X Y t,?_,cov,?_⟩
  · rw [Tree.check, Bool.and_eq_true, containsAt_iff]
    exact ⟨h,ht⟩
  · simp only [unpackP, eval_cellP, fixed, app₂, eval_constNat, eval_pairCode, ha, hb,
      eval_nodeCode, hg, eq, address, instruction]

def together (a b c d g l r : Program 2) :=
  let grew := cons a (cons b g)
  let left := weakenP l (extend c grew)
  let right := weakenP r (extend d grew)
  unpackP a b g (Clause.branch c d grew left right)

theorem together_ok {c d : Program 2}
    (ha : a.eval ρ = formulaCode (image A)) (hb : b.eval ρ = formulaCode (image B))
    (hc : c.eval ρ = formulaCode (image C)) (hd : d.eval ρ = formulaCode (image D))
    (hg : g.eval ρ = listCode formulaCode (ctx3 x y (A.conj B) (C.conj D)))
    (left : Realizes (l.eval ρ) n (ctx3 x y A C))
    (right : Realizes (r.eval ρ) n (ctx3 x y B D)) :
    Realizes ((together a b c d g l r).eval ρ) n (ctx3 x y (A.conj B) (C.conj D)) := by
  have h := cons_ok ha (cons_ok hb hg)
  refine unpack_ok ha hb hg (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (branch_ok hc hd h ?_ (import_ok (extended hc h) left ?_)
      (import_ok (extended hd h) right ?_))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  all_goals simp only [ctx3, List.mem_cons, List.not_mem_nil, or_false]; grind

def leftF (p : Program 2) := renderP (leftCode.apply₁ (bodyP p))
def rightF (p : Program 2) := renderP (rightCode.apply₁ (bodyP p))

theorem left_eq (h : a.eval ρ = (A.conj B).code) :
    (leftF a).eval ρ = formulaCode (image A) := by
  apply rendered
  rw [app₁, eval_bodyP, h, Formula.code, body_node, eval_leftCode, unpair_pair]

theorem right_eq (h : a.eval ρ = (A.conj B).code) :
    (rightF a).eval ρ = formulaCode (image B) := by
  apply rendered
  rw [app₁, eval_bodyP, h, Formula.code, body_node, eval_rightCode, unpair_pair]

def conjunction := together (leftF first) (rightF first) (leftF second) (rightF second)
  ctxP (leftCode.apply₁ child) (rightCode.apply₁ child)

theorem conjunction_ok {s t : Nat} (left : Realizes s n (ctx3 x y A C))
    (right : Realizes t n (ctx3 x y B D)) :
    Realizes (conjunction.eval (two (problem x y (A.conj B) (C.conj D)) (pair s t)))
      n (ctx3 x y (A.conj B) (C.conj D)) := by
  have a := eval_first x y (A.conj B) (C.conj D) (pair s t)
  have b := eval_second x y (A.conj B) (C.conj D) (pair s t)
  unfold conjunction
  refine together_ok (left_eq a) (right_eq a) (left_eq b) (right_eq b)
    (eval_ctxP _ _ _ _ _) ?_ ?_
  · rw [app₁, child, project, last₂, eval_leftCode, unpair_pair]; exact left
  · rw [app₁, child, project, last₂, eval_rightCode, unpair_pair]; exact right

end TimeTravelZF.Aux.Replay.Numeric.Source.Matrix
