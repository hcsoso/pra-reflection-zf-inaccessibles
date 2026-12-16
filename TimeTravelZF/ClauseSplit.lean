import TimeTravelZF.AtomicClauses
import TimeTravelZF.CheckedAssembly

/-! Split the final denial along its right spine. Each left premise is
a clash with one of the original assumptions. The right premise keeps
all older assumptions and adds the denial of the remaining conjunction. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Clause
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation

variable {n k : Nat} {Γ : Ctx} {D : Formula}

theorem Supported.add (h : Supported Γ k D) (X : F) : Supported (X :: Γ) k D := by
  induction h with
  | last a => exact .last (List.mem_cons_of_mem _ a)
  | more a _ ih => exact .more (List.mem_cons_of_mem _ a) ih

def renderP (p : Program 2) := (render templates).apply₁ p
def extend (p g : Program 2) := nodeCode.apply₂ (fixed 8 p) g

variable {ρ : Fin 2 → Nat} {p g : Program 2}

theorem rendered (hp : p.eval ρ = D.code) :
    (renderP p).eval ρ = formulaCode (image D) := by
  rw [renderP, app₁, hp, eval_render]
  rfl

theorem extended {A : F} (ha : p.eval ρ = formulaCode A)
    (hg : g.eval ρ = listCode formulaCode Γ) :
    (extend p g).eval ρ = listCode formulaCode (A.neg :: Γ) := by
  rw [extend, app₂, fixed, app₂, eval_constNat, ha, hg, eval_nodeCode,
    eval_nodeCode, listCode_cons, formulaCode]

theorem clash_ok {A : F} (ha : p.eval ρ = formulaCode A)
    (hg : g.eval ρ = listCode formulaCode Γ) (yes : A ∈ Γ) (no : A.neg ∈ Γ) :
    Realizes ((clashP p g).eval ρ) n Γ := by
  refine ⟨.clash A,?_,Internal.Stock.noLeaves (by rfl),?_⟩
  · rw [Tree.check, Bool.and_eq_true, containsAt_iff, containsAt_iff]
    exact ⟨yes,no⟩
  · simp only [clashP, eval_cellP, fixed, app₂, eval_constNat, eval_nodeCode,
      ha, hg, address, instruction]

def branch (a b g l r : Program 2) :=
  cellP 2 (fixed 4 (pairCode.apply₂ a b)) g l r

theorem branch_ok {a b l r : Program 2} {A B : F} (ha : a.eval ρ = formulaCode A)
    (hb : b.eval ρ = formulaCode B) (hg : g.eval ρ = listCode formulaCode Γ)
    (denied : (F.conj A B).neg ∈ Γ)
    (left : Realizes (l.eval ρ) n (A.neg :: Γ))
    (right : Realizes (r.eval ρ) n (B.neg :: Γ)) :
    Realizes ((branch a b g l r).eval ρ) n Γ := by
  obtain ⟨x,hx,cx,ex⟩ := left
  obtain ⟨y,hy,cy,ey⟩ := right
  refine ⟨.split A B x y,?_,Internal.Stock.both cx cy rfl,?_⟩
  · rw [Tree.check, Bool.and_eq_true, Bool.and_eq_true, containsAt_iff]
    exact ⟨⟨denied,hx⟩,hy⟩
  · simp only [branch, eval_cellP, fixed, app₂, eval_constNat, eval_pairCode,
      eval_nodeCode, ha, hb, hg, ex, ey, address, instruction]

def clashes : Nat → Program 2 → Program 2 → Program 2
  | 0, t, ctxP => clashP (renderP t) ctxP
  | j+1, t, ctxP =>
    let a := renderP (leftCode.apply₁ (bodyP t))
    let y := rightCode.apply₁ (bodyP t)
    let b := renderP y
    branch a b ctxP (clashP a (extend a ctxP)) (clashes j y (extend b ctxP))

theorem clashes_ok (support : Supported Γ k D) (deny : (image D).neg ∈ Γ)
    (hp : p.eval ρ = D.code) (hg : g.eval ρ = listCode formulaCode Γ) :
    Realizes ((clashes k p g).eval ρ) n Γ := by
  induction k generalizing D Γ p g with
  | zero =>
    cases support with
    | last h => exact clash_ok (rendered hp) hg h deny
  | succ k ih =>
    cases support with
    | @more A B _ yes tail =>
      have fst : (leftCode.apply₁ (bodyP p)).eval ρ = A.code := by
        rw [app₁, eval_bodyP, hp, Formula.code, body_node, eval_leftCode, unpair_pair]
      have snd : (rightCode.apply₁ (bodyP p)).eval ρ = B.code := by
        rw [app₁, eval_bodyP, hp, Formula.code, body_node, eval_rightCode, unpair_pair]
      have a := rendered fst
      have b := rendered snd
      rw [clashes]
      exact branch_ok a b hg deny
        (clash_ok a (extended a hg) (List.mem_cons_of_mem _ yes) (List.mem_cons_self ..))
        (ih (tail.add _) (List.mem_cons_self ..) snd (extended b hg))

end TimeTravelZF.Aux.Replay.Numeric.Source.Clause
