import TimeTravelZF.BoundaryTIProvenanceGather
import Lean.Elab.Tactic
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.RenameForms
open Arithmetic PRLogic

theorem numeral {n : Nat} (k : Nat) : (Term.numeral (n := n) k).rename Fin.succ =
    Term.numeral k := by
  induction k with
  | zero => exact Term.rename_zero _
  | succ k ih => rw [Term.numeral,Term.rename_unary,ih]; rfl

open Lean Elab Tactic
private def head : Expr → Name
  | .forallE _ _ b _ => head b
  | e => e.getAppFn.constName?.getD .anonymous

/-- Collect only constructors of object language expressions. In
particular, program implementations are left opaque to simplification. -/
private partial def collect (env : Environment) (name : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains name || !(`TimeTravelZF).isPrefixOf name then return seen
  if [``Term.rename, ``Term.unary, ``Term.binary, ``Term.ternary, ``Term.zero, ``Term.one,
      ``Term.numeral, ``Formula.rename].contains name then return seen
  let some (.defnInfo info) := env.find? name | return seen
  if ![``PRLogic.Term, ``Formula].contains (head info.type) then return seen
  return info.value.getUsedConstants.foldl (fun acc d => collect env d acc) (seen.insert name)

elab "lift_formulas " ids:ident+ : tactic => do
  let env ← getEnv
  let mut seen : NameSet := {}
  for id in ids do
    let name ← realizeGlobalConstNoOverloadWithInfo id
    seen := collect env name seen
  let rules := (#[``Formula.weaken, ``Formula.rename, ``Term.rename_zero, ``Term.rename_one,
    ``numeral, ``Term.rename_unary, ``Term.rename_binary, ``Term.rename_ternary] ++
    seen.toList.toArray).map mkIdent
  evalTactic (← `(tactic| simp only [$[$rules:ident],*]))

theorem subNum {n m : Nat} (σ : Fin n → Term m) (k : Nat) :
    (Term.numeral k).subst σ = Term.numeral k := by
  induction k with
  | zero => exact Term.subst_zero _
  | succ k ih => rw [Term.numeral, Term.subst_unary, ih]; rfl

elab "subst_formulas " ids:ident+ : tactic => do
  let env ← getEnv
  let mut seen : NameSet := {}
  for id in ids do
    let name ← realizeGlobalConstNoOverloadWithInfo id
    seen := collect env name seen
  let rules := (#[``Formula.subst, ``Term.subst_zero, ``Term.subst_one, ``subNum,
    ``Term.subst_unary, ``Term.subst_binary, ``Term.subst_ternary] ++
    seen.toList.toArray).map mkIdent
  evalTactic (← `(tactic| simp only [$[$rules:ident],*]))

end TimeTravelZF.Inaccessible.Induction.RenameForms
