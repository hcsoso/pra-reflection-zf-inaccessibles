import TimeTravelZF.OrientEquality

/-! Congruence changes the first coordinate against the orientation
of the source comparison and the second one along it. The two cuts
supply these directed premises even when the input slots coincide. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Clause
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation

def directed (r : Rel) (x y u v g : Program 2) :=
  useClause (congruence r) (congrClosed r) 3 [v,u,y,x] g

variable {ρ : Fin 2 → Nat} {Γ : Ctx} {n i j k l : Nat} {x y u v g : Program 2}

theorem directed_ok (r : Rel) (hx : x.eval ρ = i) (hy : y.eval ρ = j)
    (hu : u.eval ρ = k) (hv : v.eval ρ = l) (hg : g.eval ρ = listCode formulaCode Γ)
    (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n)
    (left : sameAt k i ∈ Γ) (right : sameAt j l ∈ Γ)
    (pos : image (r.atom i j) ∈ Γ) (neg : (image (r.atom k l)).neg ∈ Γ) :
    Realizes ((directed r x y u v g).eval ρ) n Γ := by
  refine use_ok (congrClosed r) (by
    cases r
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) [v,u,y,x] (congr_scope r) trivial ?_ ?_ hg
  · simp only [values, List.map_cons, List.map_nil, hv, hu, hy, hx, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> assumption
  · simp only [values, List.map_cons, List.map_nil, hv, hu, hy, hx, open_congruence]
    exact .more left (.more right (.more pos (.last neg)))

def pushEq (a b ctxP : Program 2) := nodeCode.apply₂ (equalAt a b) ctxP

theorem pushEq_ok (hx : x.eval ρ = i) (hy : y.eval ρ = j)
    (hg : g.eval ρ = listCode formulaCode Γ) :
    (pushEq x y g).eval ρ = listCode formulaCode (sameAt i j :: Γ) := by
  rw [pushEq, app₂, eval_equalAt hx hy, hg, eval_nodeCode, listCode_cons]

def atomic (r : Rel) (x y u v g : Program 2) :=
  let g₁ := pushEq u x g
  let g₂ := pushEq y v g₁
  orient u x g (orient y v g₁ (directed r x y u v g₂))

theorem atomic_ok (r : Rel) (hx : x.eval ρ = i) (hy : y.eval ρ = j)
    (hu : u.eval ρ = k) (hv : v.eval ρ = l) (hg : g.eval ρ = listCode formulaCode Γ)
    (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n)
    (left : Related Γ i k) (right : Related Γ j l)
    (pos : image (r.atom i j) ∈ Γ) (neg : (image (r.atom k l)).neg ∈ Γ) :
    Realizes ((atomic r x y u v g).eval ρ) n Γ := by
  have h₁ := pushEq_ok hu hx hg
  have h₂ := pushEq_ok hy hv h₁
  exact orient_ok hu hx hg hk hi left.symm
    (orient_ok hy hv h₁ hj hl (right.add _)
      (directed_ok r hx hy hu hv h₂ hi hj hk hl
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ pos))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ neg))))

def atomProgram (r : Rel) :=
  let a := leftCode.apply₁ (.proj 0 : Program 2)
  let b := rightCode.apply₁ (.proj 0 : Program 2)
  atomic r (leftCode.apply₁ a) (rightCode.apply₁ a) (leftCode.apply₁ b)
    (rightCode.apply₁ b) (.proj 1)

theorem eval_atomProgram (r : Rel) (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n)
    (left : Related Γ i k) (right : Related Γ j l)
    (pos : image (r.atom i j) ∈ Γ) (neg : (image (r.atom k l)).neg ∈ Γ) :
    Realizes ((atomProgram r).eval
      (two (pair (pair i j) (pair k l)) (listCode formulaCode Γ))) n Γ := by
  unfold atomProgram
  refine atomic_ok r ?_ ?_ ?_ ?_ rfl hi hj hk hl left right pos neg
  all_goals simp only [app₁, project, first₂, eval_leftCode, eval_rightCode, unpair_pair]

end TimeTravelZF.Aux.Replay.Numeric.Source.Clause
