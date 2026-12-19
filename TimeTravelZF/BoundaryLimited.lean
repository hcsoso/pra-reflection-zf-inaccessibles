import TimeTravelZF.BoundaryRestricted
import Lean.Elab.Command
/-! The ordinary boundary proof uses helper functions with arbitrary
number indices. To certify the two concrete uses of least number, replay
the construction with `Bounded` as the result type. Each new declaration
goes through the kernel. This builds another proof of the same sequent.
It requires no claim that the two erased trees are definitionally equal.

Helpers between `Rows.indexed` and the least-number rule are expanded
at their call sites. The index is then either the current variable or
its shift across the numerical binder. Choosing a constructor below is
only a proposal. Its fit, width and membership arguments must typecheck
at that exact index. Other helpers are shared across all their uses. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Bounded
open Lean Elab Command

private def mentions (e : Expr) : Bool :=
  e.getUsedConstants.any fun c => c == ``Der || c == ``Raw.Target || c == ``AtDepth || c == ``Boundary.Collects

private def twin (c : Name) := `TimeTravelZF.Aux.Bounded.Copy ++ c

private structure Plan where
  done : NameSet := {}
  expand : NameMap Expr := {}

private partial def rewriteTerm (plan : Plan) (e : Expr) : Expr :=
  e.replace fun a => Id.run do
    let .const c levels := a.getAppFn | return none
    if let some body := plan.expand.find? c then
      if a.getAppNumArgs == 0 then return none
      return some (rewriteTerm plan (body.beta a.getAppArgs))
    if c == ``Der.least && a.getAppNumArgs == 9 then
      let args := a.getAppArgs
      let ctor := if args[4]!.getAppFn.isConstOf ``TimeTravelZF.Signed.Term.var then ``minimum0 else ``minimum1
      return some (mkAppN (mkConst ctor) (args.extract 0 3 ++ args.extract 5 9))
    if !a.isConst then return none
    if plan.done.contains c then return some (mkConst (twin c) levels)
    if c == ``Der then return some (mkConst ``Bounded)
    if c.getPrefix == ``Der then
      if c.getString! ∈ ["clash","keep","cut","unpack","split","doubleNeg","witness","instanceAt",
          "witnessN","instanceN","trans","edge","cover","eqMember","refl","eqContainer","eqCoord",
          "commonRoof","insertFailures","collection","regular","bankExists","bankMember","bankSupply",
          "rowDown","rowUp","calculate","nonzero","rowEq","predCases","makeGap","readGap"] then
        return some (mkConst (.str ``Bounded c.getString!))
    return none

private partial def visit (c : Name) (plan : Plan) : CoreM Plan := do
  if plan.done.contains c || plan.expand.contains c then return plan
  let some info := (← getEnv).find? c | return plan
  if let .thmInfo th := info then
    unless mentions th.type do return plan
    let mut plan := plan
    for dep in th.value.getUsedConstants do
      plan ← visit dep plan
    let type := rewriteTerm plan th.type
    let value := rewriteTerm plan th.value
    addDecl (.thmDecl {th with name := twin c, type, value, all := [twin c]})
    return {plan with done := plan.done.insert c}
  let .defnInfo d := info | return plan
  unless mentions d.type || c == ``Raw.Target || c == ``AtDepth || c == ``Boundary.Collects do return plan
  let mut plan := plan
  for dep in d.value.getUsedConstants do
    plan ← visit dep plan
  if c != ``Rows.indexed && d.value.getUsedConstants.any (fun n => n == ``Der.least || plan.expand.contains n) then
    return {plan with expand := plan.expand.insert c d.value}
  let type := rewriteTerm plan d.type
  let value := rewriteTerm plan d.value
  try
    addAndCompile (.defnDecl {d with name := twin c, type, value, all := [twin c]})
  catch e =>
    throwError "while checking {c}: {e.toMessageData}"
  return {plan with done := plan.done.insert c}

set_option maxHeartbeats 4000000 in
run_cmd do
  discard <| liftCoreM <| visit ``Boundary.universeProof {}

def verified (k : Nat) :
    Bounded 0 0 [(Boundary.image (.ex (ZF.Boundary.tower k))).neg, Boundary.hypothesis k] :=
  Copy.TimeTravelZF.Aux.Boundary.universeProof k

end TimeTravelZF.Aux.Bounded
