import TimeTravelZF.ClauseSplit

/-! Open one binder at a time, instantiating the source formula before
rendering the next denial. No traversal of the closed proof is needed. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Clause
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation

variable {n k : Nat} {Γ : Ctx} {D : Formula} {ρ : Fin 2 → Nat} {p g : Program 2}

def openP (a i ctxP child : Program 2) :=
  cellP 1 (fixed 7 (pairCode.apply₂ a i)) ctxP child (constNat 2 0)

theorem open_ok {a i l : Program 2} {A : F} {j : Nat}
    (ha : a.eval ρ = formulaCode A) (hi : i.eval ρ = j)
    (hg : g.eval ρ = listCode formulaCode Γ) (bound : j < n) (denied : A.ex.neg ∈ Γ)
    (child : Realizes (l.eval ρ) n ((A.inst j).neg :: Γ)) :
    Realizes ((openP a i g l).eval ρ) n Γ := by
  obtain ⟨x,hx,cx,ex⟩ := child
  refine ⟨.instanceAt A j x,?_,cx,?_⟩
  · simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq, containsAt_iff]
    exact ⟨⟨bound,denied⟩,hx⟩
  · simp only [openP, eval_cellP, fixed, app₂, eval_constNat, eval_pairCode,
      eval_nodeCode, ha, hi, hg, ex, address, instruction]

def specialize (splits : Nat) : List (Program 2) → Program 2 → Program 2 → Program 2
  | [], t, ctxP => clashes splits t ctxP
  | i :: is, t, ctxP =>
    let a := bodyP t
    let next := formulaInstantiate.apply₂ a i
    openP (renderP a) i ctxP (specialize splits is next (extend (renderP next) ctxP))

def values (ρ : Fin 2 → Nat) (xs : List (Program 2)) := xs.map (fun x => x.eval ρ)

theorem specialize_ok (args : List (Program 2)) (shape : binders args.length D)
    (bounds : ∀ j ∈ values ρ args, j < n)
    (support : Supported Γ k (openAt D (values ρ args))) (deny : (image D).neg ∈ Γ)
    (hp : p.eval ρ = D.code) (hg : g.eval ρ = listCode formulaCode Γ) :
    Realizes ((specialize k args p g).eval ρ) n Γ := by
  induction args generalizing D Γ p g with
  | nil =>
    change Supported Γ k (openAt D []) at support
    rw [openAt] at support
    exact clashes_ok support deny hp hg
  | cons i is ih =>
    cases D <;> simp only [List.length_cons, binders] at shape <;> try contradiction
    case ex A =>
      have ha : (bodyP p).eval ρ = A.code := by rw [eval_bodyP, hp, Formula.code, body_node]
      have next : (formulaInstantiate.apply₂ (bodyP p) i).eval ρ =
          (A.instantiate (i.eval ρ)).code := by rw [app₂, ha, eval_formulaInstantiate]
      have fits : binders is.length (A.instantiate (i.eval ρ)) :=
        (binders_rename _ _ _).mpr shape
      have child := ih fits (fun j hj => bounds j (List.mem_cons_of_mem _ hj))
        (support.add (image (A.instantiate (i.eval ρ))).neg) (List.mem_cons_self ..)
        next (extended (rendered next) hg)
      rw [show image (A.instantiate (i.eval ρ)) = (image A).inst (i.eval ρ) from
        tr_inst templates _ _] at child
      exact open_ok (rendered ha) rfl hg (bounds _ (List.mem_cons_self ..)) deny child

theorem cut_ok {a l r : Program 2} {A : F} (ha : a.eval ρ = formulaCode A)
    (hg : g.eval ρ = listCode formulaCode Γ) (fits : A.Fits n 0)
    (left : Realizes (l.eval ρ) n (A :: Γ)) (right : Realizes (r.eval ρ) n (A.neg :: Γ)) :
    Realizes ((cutP a g l r).eval ρ) n Γ := by
  obtain ⟨x,hx,cx,ex⟩ := left
  obtain ⟨y,hy,cy,ey⟩ := right
  refine ⟨.cut A x y,?_,Internal.Stock.both cx cy rfl,?_⟩
  · simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨fits,hx⟩,hy⟩
  · simp only [cutP, eval_cellP, fixed, app₂, eval_constNat,
      eval_nodeCode, ha, hg, ex, ey, address, instruction]

def useClause (D : Formula) (d : Closed (image D)) (k : Nat)
    (args : List (Program 2)) (ctxP : Program 2) :=
  let src := fixedZF 2 D
  let a := renderP src
  let left := weakenP (Quote.addr d.proof [image D]) (nodeCode.apply₂ a ctxP)
  let right := specialize k args src (extend a ctxP)
  cutP a ctxP left right

theorem use_ok (d : Closed (image D)) (mem : Internal.Stock.book d ∈ Internal.Stock.helpers) (args : List (Program 2))
    (scope : D.Scoped 0) (shape : binders args.length D)
    (bounds : ∀ j ∈ values ρ args, j < n) (support : Supported Γ k (openAt D (values ρ args)))
    (hg : g.eval ρ = listCode formulaCode Γ) :
    Realizes ((useClause D d k args g).eval ρ) n Γ := by
  have ha := rendered (eval_fixedZF (m := 2) D ρ)
  have grow : (nodeCode.apply₂ (renderP (fixedZF 2 D)) g).eval ρ =
      listCode formulaCode (image D :: Γ) := by rw [app₂, ha, hg, eval_nodeCode, listCode_cons]
  have fit := F.embed_fits (templates.preservesScope (Formula.scoped_mono scope (Nat.zero_le n))) 0
  exact cut_ok ha hg fit
    ⟨d.use,d.checked (List.mem_cons_self ..),Internal.Stock.helperUse mem _,eval_weakenP _ _ _ (Quote.eval_addr _ _ _) grow⟩
    (specialize_ok args shape bounds (support.add _) (List.mem_cons_self ..)
      (eval_fixedZF D ρ) (extended ha hg))

end TimeTravelZF.Aux.Replay.Numeric.Source.Clause
