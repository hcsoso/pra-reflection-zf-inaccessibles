import TimeTravelZF.SkeletonAddress

/-! A raw witness satisfies exact membership. Open the denied interpreted
existential at that same fresh slot. The comparison then needs only the
raw law and the denial of the interpreted law. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Schema
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation Clause Matrix

def extract (proof : Program 2) :=
  bodyP (bodyP (tagP (rightCode.apply₁ (rightCode.apply₁ (tagP proof)))))

theorem extract_eq {ρ : Fin 2 → Nat} {p : Program 2} {n : Nat} {X : F}
    (h : Realizes (p.eval ρ) n [X.ex.neg]) :
    (extract p).eval ρ = formulaCode X := by
  obtain ⟨t,_,_,e⟩ := h
  have c : (unpair (unpair (tag (address t [X.ex.neg]))).2).2 =
      listCode formulaCode [X.ex.neg] := context_address _ _
  simp only [extract, eval_bodyP, eval_tagP, app₁, eval_rightCode, e, c, listCode_cons,
    tag_node, formulaCode, body_node]

def bridge (x liftedX b shifted proof next : Program 2) :=
  let ex := fixed 10 x
  let g := extend b (constNat 2 0)
  let denial := fixed 10 shifted
  let childCtx := extend denial (single x)
  let child := openP shifted (constNat 2 0) childCtx (weakenP next (extend (bodyP b) childCtx))
  let left := witnessP x (cons ex g) (weakenP child
    (cons x (cons liftedX (extend denial (constNat 2 0)))))
  cutP ex g left (weakenP proof (extend ex g))

theorem bridge_ok {ρ : Fin 2 → Nat} {x liftedX b shifted proof next : Program 2}
    {X Y : F} {n : Nat} (hx : x.eval ρ = formulaCode X)
    (hl : liftedX.eval ρ = formulaCode X.ex.lift)
    (hb : b.eval ρ = formulaCode Y.ex)
    (hs : shifted.eval ρ = formulaCode (Y.rename (up Nat.succ)))
    (fit : X.ex.Fits n 0)
    (raw : Realizes (proof.eval ρ) n [X.ex.neg])
    (child : Realizes (next.eval ρ) (n+1) [X,Y.neg]) :
    Realizes ((bridge x liftedX b shifted proof next).eval ρ) n [Y.ex.neg] := by
  have z : (constNat 2 0).eval ρ = listCode formulaCode [] := eval_constNat 0 _
  have e : (fixed 10 x).eval ρ = formulaCode X.ex := by
    rw [fixed, app₂, eval_constNat, hx, eval_nodeCode]; rfl
  have sh : (fixed 10 shifted).eval ρ = formulaCode Y.ex.lift := by
    rw [fixed, app₂, eval_constNat, hs, eval_nodeCode]; rfl
  have b' : (bodyP b).eval ρ = formulaCode Y := by
    rw [eval_bodyP, hb, formulaCode, body_node]
  have g := extended hb z
  have cg := extended sh (single_ok hx)
  unfold bridge
  refine cut_ok e g fit (witness_ok hx (cons_ok e g) (List.mem_cons_self ..) ?_)
    (import_ok (extended e g) raw ?_)
  · refine import_ok (cons_ok hx (cons_ok hl (extended sh z)))
      (open_ok hs (eval_constNat 0 ρ) cg (Nat.succ_pos _) (List.mem_cons_self ..) ?_) ?_
    · rw [Der.cancel]
      refine import_ok (extended b' cg) child ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      grind
    · intro W h
      change W ∈ [X,X.ex.lift,Y.ex.lift.neg]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      exact h.elim (fun a => Or.inr (Or.inr a)) Or.inl
  · intro W h
    cases List.mem_singleton.mp h
    exact List.mem_cons_self ..

end TimeTravelZF.Aux.Replay.Numeric.Source.Schema
