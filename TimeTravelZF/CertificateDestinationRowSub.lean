import TimeTravelZF.CertificateDestinationRoutes
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.RowSubstitution
open Arithmetic PRLogic RenameForms
open Inaccessible.Deduction.Permanent.Merge.Reserve

open Lean Elab Tactic
private def head : Expr → Name
  | .forallE _ _ b _ => head b
  | e => e.getAppFn.constName?.getD .anonymous

/-- Also unfold constructors of rows and headers. In
particular, program implementations are left opaque to simplification. -/
private partial def collect (env : Environment) (name : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains name || !(`TimeTravelZF).isPrefixOf name then return seen
  if [``Term.rename, ``Term.unary, ``Term.binary, ``Term.ternary, ``Term.zero, ``Term.one,
      ``Term.numeral, ``Formula.rename].contains name then return seen
  let some (.defnInfo info) := env.find? name | return seen
  if ![``PRLogic.Term, ``Formula, ``History.Row, ``History.Header].contains (head info.type) then return seen
  return info.value.getUsedConstants.foldl (fun acc d => collect env d acc) (seen.insert name)

elab "subst_history_rows " ids:ident+ : tactic => do
  let env ← getEnv
  let mut seen : NameSet := {}
  for id in ids do
    let name ← realizeGlobalConstNoOverloadWithInfo id
    seen := collect env name seen
  let rules := (#[``Formula.subst, ``Provenance.subHeader, ``Provenance.subRow, ``Term.subst_zero, ``Term.subst_one, ``subNum,
    ``Term.subst_unary, ``Term.subst_binary, ``Term.subst_ternary] ++
    seen.toList.toArray).map mkIdent
  evalTactic (← `(tactic| simp only [$[$rules:ident],*]))

end TimeTravelZF.Inaccessible.Induction.RowSubstitution