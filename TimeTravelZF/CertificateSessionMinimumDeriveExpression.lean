import TimeTravelZF.CertificateSessionMinimumExpressible
import Lean.Elab.Tactic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
open PRLogic
namespace SyntaxProof
open Lean Meta Elab Tactic

private partial def derive (s : Expr) (known : Array (Expr × Expr)) (raw : Expr) : MetaM Expr :=
  withIncRecDepth do
    let e := raw.consumeMData.headBeta
    unless e.containsFVar s.fvarId! do return ← mkAppM ``Expressible.const #[e]
    for (x,p) in known do
      if e == x then return p
    if e == s then return mkConst ``Expressible.variableArg
    let ops := #[(``PRLogic.Term.unary, ``Expressible.unary, 1),
      (``PRLogic.Term.binary, ``Expressible.binary, 2),
      (``PRLogic.Term.ternary, ``Expressible.ternary, 3)]
    for (name,op,n) in ops do
      if e.isAppOf name then
        let args := e.getAppArgs
        let u := args[args.size - n - 1]!
        if u.containsFVar s.fvarId! then throwError "Variable program in {e}"
        let children ← (args.extract (args.size - n) args.size).mapM (derive s known)
        return ← mkAppM op (#[u] ++ children)
    if let .letE _ _ v b _ := e then return ← derive s known (b.instantiate1 v)
    if let some smaller ← unfoldDefinition? e true then return ← derive s known smaller
    throwError "Missing substitution law for {e}"

elab "derive_expression" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    unless t.isAppOf ``Expressible do throwError "Expected Expressible"
    withLocalDeclD `xs (mkApp (mkConst ``PRLogic.Term) (mkNatLit 2)) fun s => do
      let mut known := #[]
      for a in ← getLCtx do
        if a.type.isAppOf ``Expressible then
          known := known.push ((mkApp a.type.appArg! s).headBeta, a.toExpr)
      let p ← derive s known (mkApp t.appArg! s)
      unless ← isDefEq (← inferType p) t do throwError "Expression does not match target"
      g.assign p
      replaceMainGoal []

end SyntaxProof
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
