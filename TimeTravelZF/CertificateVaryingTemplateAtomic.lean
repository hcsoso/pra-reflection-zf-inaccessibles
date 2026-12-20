import TimeTravelZF.CertificateVaryingTraversal

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Varying
open Aux ZF ZF.ObjectTranslation ZF.Bisimulation
open F Rows Agreement
variable {I : Type} {w : Nat} {n m : Nat} {Γ : ZF.Context} {D A : ZF.Formula}
variable {i j k l u : Nat}

namespace Template

open Lean Elab Tactic in
elab "expand_normalize" : tactic => do
  let g ← getMainGoal
  let g' ← g.deltaTarget fun nm =>
    nm.getString! == "normalize" && nm.getPrefix.getString! == "Aux"
  replaceMainGoal [g']

private theorem diff : belongs ≠ same := by decide

set_option maxHeartbeats 400000 in
theorem atomic (env : I → Fin w → Nat) (a b : I → Nat)
    (kind : D = templates.equality ∨ D = templates.membership)
    (hi : ∀ z, i < a z) (hj : ∀ z, j < a z) (hk : ∀ z, k < a z) (hl : ∀ z, l < a z)
    (p : templates.Related Γ i k) (q : templates.Related Γ j l)
    (pos : atom D i j ∈ Γ) (neg : (atom D k l).neg ∈ Γ) :
    UniformTree env (fun z =>
      Der.erase ((transportAt (b z)).atomic kind (hi z) (hj z) (hk z) (hl z) p q pos neg)) := by
  have h := Context.const env (Γ.map embed)
  simp only [transportAt]
  expand_normalize
  simp only [Der.assertSame]
  apply UniformTree.cut
  · apply UniformTree.cut
    · rcases kind with rfl | rfl
      · simp only [templates,↓reduceDIte]
        direct_tree h
      · simp only [templates,diff,↓reduceDIte]
        direct_tree h
        all_goals
          intro z
          apply sameTail
          simp only [F.inst,F.rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq] <;> rfl
    · by_cases e : j = l
      · subst l
        simp only [↓reduceDIte]
        direct_tree h
      · by_cases f : atom same j l ∈ Γ <;>
          simp only [e,f,↓reduceDIte] <;> direct_tree h
  · by_cases e : k = i
    · subst i
      simp only [↓reduceDIte]
      direct_tree h
    · by_cases f : atom same k i ∈ Γ <;>
        simp only [e,f,↓reduceDIte] <;> direct_tree h

end Template
end TimeTravelZF.Arithmetic.Certificate.Varying