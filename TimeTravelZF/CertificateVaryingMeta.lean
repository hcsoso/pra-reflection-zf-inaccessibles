import TimeTravelZF.CertificateVaryingRow
import Lean.Elab.Tactic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Varying
open Aux

theorem transport {I : Type} {k : Nat} {env : I → Fin k → Nat}
    (a b : I → Nat) (G H : I → Ctx)
    (e : ∀ j, Der (a j) (b j) (G j) = Der (a j) (b j) (H j))
    (p : ∀ j, Der (a j) (b j) (H j)) (same : ∀ j, G j = H j)
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => ((e j).mpr (p j)).erase) := by
  have h : (fun j => ((e j).mpr (p j)).erase) = fun j => (p j).erase :=
    funext fun j => BinderCode.eraseMpr _ _ (same j)
  rw [h]
  exact u

namespace BuildTree
open Lean Meta Elab Tactic

private partial def head (e : Expr) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  if e.getAppFn.isLambda && e.isApp then return ← head (e.getAppFn.beta e.getAppArgs)
  if e.isLet then return ← head (e.letBody!.instantiate1 e.letValue!)
  if e.isAppOf ``Eq.mpr || e.isAppOf ``Eq.mp then return e
  if let some c := e.getAppFn.constName? then
    if c.getPrefix == ``Der && (← getConstInfo c).isCtor then return e
  if let some x ← unfoldDefinition? e then return ← head x
  if let some x ← reduceRecMatcher? e then return ← head x
  if let some x ← reduceProj? e then return ← head x
  let t ← whnf e
  if t != e then return ← head t
  throwError "Unexpected proof head {e.getAppFn.constName?}, {e.getAppNumArgs} args"

private structure Data where
  env : Expr
  j : Expr
  ctx : Expr

private def fixed (d : Data) (x : Expr) : MetaM Expr := do
  if x.containsFVar d.j.fvarId! then throwError "Varying instruction argument {x}"
  return x

private partial def context (d : Data) (x : Expr) : MetaM Expr := do
  let x := x.consumeMData.headBeta
  if !x.containsFVar d.j.fvarId! then return ← mkAppM ``Context.const #[d.env,x]
  let args := x.getAppArgs
  if x.isAppOf ``List.cons then
    return ← mkAppM ``Context.add #[← fixed d args[1]!, ← context d args[2]!]
  if x.isAppOf ``List.map then
    let rule := if args[2]!.isConstOf ``F.lift then ``Context.object else ``Context.number
    return ← mkAppM rule #[← context d args[3]!]
  let tgt ← mkAppM ``Context #[d.env,← mkLambdaFVars #[d.j] x]
  if ← isDefEq (← inferType d.ctx) tgt then return d.ctx
  if let some y ← unfoldDefinition? x then return ← context d y
  throwError "Unknown varying context {x}"

private abbrev Search := StateT (Array MVarId) MetaM

private partial def build (d : Data) (e : Expr) : Search Expr := do
  let x ← head e
  let args := x.getAppArgs
  let c := x.getAppFn.constName!
  if c == ``Eq.mpr || c == ``Eq.mp then
    let some (_,lhs,rhs) := (← inferType args[2]!).eq? | throwError "Expected equality"
    let (lhs,rhs) := if c == ``Eq.mpr then (lhs,rhs) else (rhs,lhs)
    let eq ← if c == ``Eq.mpr then pure args[2]! else mkEqSymm args[2]!
    unless lhs.isAppOf ``Der && rhs.isAppOf ``Der do throwError "Unexpected cast {lhs} {rhs}"
    let a := lhs.getAppArgs
    let b := rhs.getAppArgs
    let lam := fun v => mkLambdaFVars #[d.j] v
    let goal ← mkForallFVars #[d.j] (← mkEq a[2]! b[2]!)
    let h ← mkFreshExprMVar goal
    modify (·.push h.mvarId!)
    return ← mkAppM ``transport #[← lam a[0]!,← lam a[1]!,← lam a[2]!,← lam b[2]!,
      ← lam eq,← lam args[3]!,h,← build d args[3]!]
  let child (i : Nat) := build d args[args.size-i]!
  if c == ``Der.keep then
    return ← mkAppM ``UniformTree.keep #[← context d args[3]!,← child 1]
  if c == ``Der.cut then
    return ← mkAppM ``UniformTree.cut #[← fixed d args[3]!,← child 2,← child 1]
  if c == ``Der.split then
    return ← mkAppM ``UniformTree.split #[← fixed d args[3]!,← fixed d args[4]!,← child 2,← child 1]
  if [``Der.unpack,``Der.instanceAt,``Der.instanceN].contains c then
    return ← mkAppM (.str ``UniformTree c.getString!)
      #[← fixed d args[3]!,← fixed d args[4]!,← child 1]
  if [``Der.witness,``Der.witnessN,``Der.doubleNeg].contains c then
    return ← mkAppM (.str ``UniformTree c.getString!) #[← fixed d args[3]!,← child 1]
  let treeName := Name.str ``Tree c.getString!
  let arity := (← getConstInfoCtor treeName).numFields
  let fields ← (args.extract 3 (3+arity)).mapM (fun v => do fixed d v)
  return ← mkAppM ``UniformTree.constant #[d.env,mkAppN (mkConst treeName) fields]

elab "vary_tree " h:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← goal.getType
  unless tgt.isAppOf ``UniformTree do throwError "Expected UniformTree"
  let args := tgt.getAppArgs
  let ctx ← getFVarId h
  let (pr,gs) ← withLocalDeclD `j args[1]! fun j => do
    let t := (mkApp args[3]! j).headBeta
    unless t.isAppOf ``Der.erase do throwError "Expected an erasure, got {t.getAppFn}"
    (build ⟨args[2]!,j,mkFVar ctx⟩ t.appArg!).run #[]
  unless ← isDefEq (← inferType pr) tgt do throwError "Result mismatch"
  goal.assign pr
  replaceMainGoal gs.toList

end BuildTree
end TimeTravelZF.Arithmetic.Certificate.Varying