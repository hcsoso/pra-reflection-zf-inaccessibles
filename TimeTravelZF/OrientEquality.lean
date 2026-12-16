import TimeTravelZF.ClauseOpening

/-! A coordinate can be unchanged, justified in the required direction,
or justified in reverse. A cut on the requested equality makes these
three cases present the same interface to the next proof. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Clause
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation

def Related (Γ : Ctx) (i j : Nat) :=
  i = j ∨ sameAt i j ∈ Γ ∨ sameAt j i ∈ Γ

theorem Related.symm {Γ : Ctx} {i j : Nat} (h : Related Γ i j) : Related Γ j i := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem Related.add {Γ : Ctx} {i j : Nat} (h : Related Γ i j) (X : F) : Related (X :: Γ) i j := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
  · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h))

private def searchStep : Program 3 :=
  ifOne (equalP (.proj 0) (.proj 2)) (constNat 3 1) (.proj 1)

def search := Lists.fold (constNat 1 0) searchStep

theorem eval_search (Γ : Ctx) (A : F) :
    search.eval (two (listCode formulaCode Γ) (formulaCode A)) = 1 ↔ A ∈ Γ := by
  induction Γ with
  | nil => simp only [search, listCode_nil, Lists.fold_nil, eval_constNat]; simp
  | cons B Γ ih =>
    unfold search at *
    rw [listCode_cons, Lists.fold_cons]
    simp only [searchStep, eval_ifOne, eval_equalP, project, first₃, second₃, last₃,
      formulaCode_eq, eval_constNat, List.mem_cons]
    by_cases h : B = A
    · simp [h]
    · simp only [ite_eq_right h, Ne.symm h, false_or]
      exact ih

def equalAt (x y : Program 2) := renderP (fixed 0 (pairCode.apply₂ x y))

variable {ρ : Fin 2 → Nat} {Γ : Ctx} {n i j : Nat} {x y g : Program 2}

theorem eval_equalAt (hx : x.eval ρ = i) (hy : y.eval ρ = j) :
    (equalAt x y).eval ρ = formulaCode (sameAt i j) := by
  have h : (fixed 0 (pairCode.apply₂ x y)).eval ρ = (Formula.eq i j).code := by
    rw [fixed, app₂, eval_constNat, app₂, hx, hy, eval_pairCode, eval_nodeCode, Formula.code]
  exact rendered h

def reflex (u ctxP : Program 2) :=
  reflWith u (Quote.form (diagonal 0).neg) (equalAt u u) ctxP
    (Quote.addr diagonalLeaf.proof [failure])

theorem reflex_ok (hx : x.eval ρ = i) (hg : g.eval ρ = listCode formulaCode Γ)
    (hi : i < n) (h : (sameAt i i).neg ∈ Γ) :
    Realizes ((reflex x g).eval ρ) n Γ :=
  ⟨reflTree i, refl_checked hi h, Internal.Stock.reflSupport _ _, eval_reflWith _ _ _ _ _ _ hx
    (Quote.eval_form _ _) (eval_equalAt hx hx) hg (Quote.eval_addr _ _ _)⟩

def reverseEq (u v ctxP : Program 2) := useClause symmetry symmClosed 1 [u,v] ctxP

theorem reverse_ok (hx : x.eval ρ = i) (hy : y.eval ρ = j)
    (hg : g.eval ρ = listCode formulaCode Γ) (hi : i < n) (hj : j < n)
    (yes : sameAt j i ∈ Γ) (no : (sameAt i j).neg ∈ Γ) :
    Realizes ((reverseEq x y g).eval ρ) n Γ := by
  refine use_ok symmClosed (List.mem_cons_self ..) [x,y] symm_scope trivial ?_ ?_ hg
  · simp only [values, List.map_cons, List.map_nil, hx, hy, List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> assumption
  · simp only [values, List.map_cons, List.map_nil, hx, hy, open_symmetry]
    exact .more yes (.last no)

def justify (u v ctxP : Program 2) :=
  let eq := equalAt u v
  ifOne (equalP u v) (reflex u ctxP)
    (ifOne (search.apply₂ ctxP eq) (clashP eq ctxP) (reverseEq u v ctxP))

theorem justify_ok (hx : x.eval ρ = i) (hy : y.eval ρ = j)
    (hg : g.eval ρ = listCode formulaCode Γ) (hi : i < n) (hj : j < n)
    (h : Related Γ i j) (no : (sameAt i j).neg ∈ Γ) :
    Realizes ((justify x y g).eval ρ) n Γ := by
  have eq := eval_equalAt hx hy
  simp only [justify, eval_ifOne, eval_equalP, hx, hy]
  split
  next same => rw [← same] at no; exact reflex_ok hx hg hi no
  next diff =>
    have found : (search.apply₂ g (equalAt x y)).eval ρ = 1 ↔ sameAt i j ∈ Γ := by
      rw [app₂, hg, eq, eval_search]
    split
    next yes => exact clash_ok eq hg (found.mp yes) no
    next miss => exact reverse_ok hx hy hg hi hj ((h.resolve_left diff).resolve_left (mt found.mpr miss)) no

def orient (u v ctxP next : Program 2) :=
  let a := equalAt u v
  cutP a ctxP next (justify u v (extend a ctxP))

theorem orient_ok {next : Program 2} (hx : x.eval ρ = i) (hy : y.eval ρ = j)
    (hg : g.eval ρ = listCode formulaCode Γ) (hi : i < n) (hj : j < n)
    (h : Related Γ i j) (child : Realizes (next.eval ρ) n (sameAt i j :: Γ)) :
    Realizes ((orient x y g next).eval ρ) n Γ := by
  have fit : (sameAt i j).Fits n 0 :=
    F.embed_fits (templates.preservesScope (A := .eq i j) ((Formula.scoped_eq _ _ _).mpr ⟨hi,hj⟩)) 0
  have a := eval_equalAt hx hy
  exact cut_ok a hg fit child
    (justify_ok hx hy (extended a hg) hi hj (h.add _) (List.mem_cons_self ..))

end TimeTravelZF.Aux.Replay.Numeric.Source.Clause
