import TimeTravelZF.CertificateVaryingRules

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Varying.RawCode
open Aux ZF ZF.ObjectTranslation Aux.Raw
variable {n m r s u v i j k l : Nat} {Γ : ZF.Context} {D A : ZF.Formula}

open Lean Elab Tactic in
elab "expand_raw" : tactic => do
  let g ← getMainGoal
  let g' ← g.deltaTarget fun nm =>
    ["normalize","chain","transport"].contains nm.getString! && nm.getPrefix.getString! == "Raw"
  replaceMainGoal [g']

theorem atomic (kind : D = identity.equality ∨ D = identity.membership)
    (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n)
    (hi' : i < r) (hj' : j < r) (hk' : k < r) (hl' : l < r)
    (a : identity.Related Γ i k) (b : identity.Related Γ j l)
    (pos : atom D i j ∈ Γ) (neg : (atom D k l).neg ∈ Γ) :
    Der.erase ((Raw.rules m).atomic kind hi hj hk hl a b pos neg) =
    Der.erase ((Raw.rules s).atomic kind hi' hj' hk' hl' a b pos neg) := by
  rcases kind with rfl | rfl <;> simp only [Raw.rules]
  all_goals
    expand_raw
    have ne : identity.membership ≠ identity.equality := by decide
    simp only [Der.assertEq,Der.assertMem,Der.symmEq,ne,↓reduceDIte]
    repeat' first | rfl | split <;> subst_vars

end TimeTravelZF.Arithmetic.Certificate.Varying.RawCode