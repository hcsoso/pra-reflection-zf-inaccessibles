import TimeTravelZF.EqualitySubstitution

/-! Each parameter removed from the ambient depth adds one universal
quantifier. Keep the source formula next to the proof address so the
next step can compute its lift without decoding a proof tree. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Schema
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation Clause Matrix

def single (a : Program 2) := cons a (constNat 2 0)

theorem single_ok {a : Program 2} {ρ : Fin 2 → Nat} {X : F}
    (ha : a.eval ρ = formulaCode X) :
    (single a).eval ρ = listCode formulaCode [X] :=
  cons_ok ha (eval_constNat 0 ρ)

def wrap (a e lifted g l : Program 2) :=
  let next := weakenP l (cons a (single lifted))
  flipP e (single g) (witnessP a (single e) next)

theorem wrap_ok {a e lifted g l : Program 2} {ρ : Fin 2 → Nat} {X : F} {n : Nat}
    (ha : a.eval ρ = formulaCode X) (he : e.eval ρ = formulaCode X.ex)
    (hl : lifted.eval ρ = formulaCode X.ex.lift)
    (hg : g.eval ρ = formulaCode X.ex.neg.neg)
    (prev : Realizes (l.eval ρ) (n+1) [X]) :
    Realizes ((wrap a e lifted g l).eval ρ) n [X.ex.neg.neg] := by
  unfold wrap
  refine flip_ok he (single_ok hg) (List.mem_cons_self ..)
    (witness_ok ha (single_ok he) (List.mem_cons_self ..) ?_) ?_
  · exact import_ok (cons_ok ha (single_ok hl)) prev
      (by intro Y h; cases List.mem_singleton.mp h; exact List.mem_cons_self ..)
  · intro Y h
    cases List.mem_singleton.mp h
    exact List.mem_cons_self ..

def universal (p : Program 2) := fixed 2 (fixed 4 (fixed 2 p))

theorem universal_ok {p : Program 2} {ρ : Fin 2 → Nat} {A : Formula}
    (h : p.eval ρ = A.code) : (universal p).eval ρ = A.all.code := by
  simp only [universal, fixed, app₂, eval_constNat, h, eval_nodeCode, Formula.all, Formula.code]

def addBinder (p l : Program 2) :=
  let a := fixed 2 p
  let e := fixed 4 a
  let g := fixed 2 (universal p)
  wrap (renderP a) (renderP e) (renderP (formulaLift.apply₁ e)) (renderP g) l

theorem addBinder_ok {p l : Program 2} {ρ : Fin 2 → Nat} {A : Formula} {n : Nat}
    (h : p.eval ρ = A.code) (prev : Realizes (l.eval ρ) (n+1) [(image A).neg]) :
    Realizes ((addBinder p l).eval ρ) n [(image A.all).neg] := by
  have a : (fixed 2 p).eval ρ = A.neg.code := by
    rw [fixed, app₂, eval_constNat, h, eval_nodeCode, Formula.code]
  have e : (fixed 4 (fixed 2 p)).eval ρ = A.neg.ex.code := by
    rw [fixed, app₂, eval_constNat, a, eval_nodeCode]
    simp only [Formula.code]
  have g : (fixed 2 (universal p)).eval ρ = A.all.neg.code := by
    rw [fixed, app₂, eval_constNat, universal_ok h, eval_nodeCode, Formula.code]
  have lift : (formulaLift.apply₁ (fixed 4 (fixed 2 p))).eval ρ = A.neg.ex.lift.code := by
    rw [app₁, e, eval_formulaLift]
  have hl : image A.neg.ex.lift = (image A.neg.ex).lift := by
    have t := target_lift templates [A.neg.ex]
    exact (List.cons.inj t).1
  have hl' := rendered lift
  rw [hl] at hl'
  exact wrap_ok (rendered a) (rendered e) hl' (rendered g) prev

def advance : Program 2 :=
  let p := leftCode.apply₁ (.proj 0 : Program 2)
  let l := rightCode.apply₁ (.proj 0 : Program 2)
  pairCode.apply₂ (universal p) (addBinder p l)

def Valid (n : Nat) (A : Formula) (s : Nat) : Prop :=
  ∃ v, s = pair A.code v ∧ Realizes v n [(image A).neg]

theorem advance_ok {n : Nat} {A : Formula} {s : Nat} (h : Valid (n+1) A s) :
    Valid n A.all (advance.eval (two s 0)) := by
  obtain ⟨v,rfl,hv⟩ := h
  let ρ := two (pair A.code v) 0
  have hp : (leftCode.apply₁ (.proj 0 : Program 2)).eval ρ = A.code := by
    rw [app₁, project, eval_leftCode, show ρ 0 = pair A.code v from rfl, unpair_pair]
  have hl : (rightCode.apply₁ (.proj 0 : Program 2)).eval ρ = v := by
    rw [app₁, project, eval_rightCode, show ρ 0 = pair A.code v from rfl, unpair_pair]
  unfold advance
  rw [app₂, eval_pairCode, universal_ok hp]
  exact ⟨_,rfl,addBinder_ok hp (hl.symm ▸ hv : Realizes
    ((rightCode.apply₁ (.proj 0 : Program 2)).eval ρ) (n+1) [(image A).neg])⟩

def repeatP (f : Program 2) : Program 2 :=
  .recNat (.proj 0) (f.apply₂ (.proj 1) (constNat 3 0))

theorem repeat_succ (f : Program 2) (k s : Nat) :
    (repeatP f).eval (two (k+1) s) =
      f.eval (two ((repeatP f).eval (two k s)) 0) := by
  change (f.apply₂ (.proj 1) (constNat 3 0)).eval
    (three k ((repeatP f).eval (two k s)) s) = _
  rw [app₂, project, second₃, eval_constNat]

theorem repeat_first (f : Program 2) (k s : Nat) :
    (repeatP f).eval (two (k+1) s) =
      (repeatP f).eval (two k (f.eval (two s 0))) := by
  induction k with
  | zero => rw [repeat_succ]; rfl
  | succ k ih => rw [repeat_succ, ih, ← repeat_succ]

theorem close_ok {n k s : Nat} {A : Formula} (h : Valid (n+k) A s) :
    Valid n (A.close k) ((repeatP advance).eval (two k s)) := by
  induction k generalizing A s with
  | zero => exact h
  | succ k ih =>
    rw [repeat_first, Formula.close]
    exact ih (advance_ok h)

end TimeTravelZF.Aux.Replay.Numeric.Source.Schema
