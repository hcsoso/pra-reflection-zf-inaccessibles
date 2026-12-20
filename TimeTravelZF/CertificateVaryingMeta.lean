import TimeTravelZF.CertificateVaryingDirect

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Varying
open Aux

namespace BuildTree
open Lean Meta Elab Tactic

private def shortcut (name : Name) : MetaM (Option (Name × Nat)) := do
  let rules := [
    (``Der.sameJoin,`generalJoin,5), (``Der.sameRefl,`generalRefl,3),
    (``Rows.successorLaw,`successorTree,6),
    (``Relation.encode,`encodeTree,4), (``Agreement.bisim,`bisimTree,2),
    (``Agreement.forth,`forthTree,2), (``Agreement.back,`backTree,2),
    (``Agreement.sameOfAgree,`agreeTree,4), (``Rows.ruleOut,`ruleOutTree,5),
    (``Rows.noFailure,`noFailureTree,3), (``Rows.equivalent,`equivalentTree,5)]
  for (c,t,k) in rules do
    if c == name then
      let rule := `TimeTravelZF.Arithmetic.Certificate.Varying ++ t
      if (← getEnv).contains rule then return some (rule,k)
  return none

/-- Additional rules mirror the namespaces below Aux. A rule consumes the
environment, varying widths, fixed indices, coded numerical terms and
contexts, then the proof families in the source declaration's order. -/
private def specialized (c : Name) : MetaM (Option Name) := do
  unless (`TimeTravelZF.Aux).isPrefixOf c do return none
  let rule := c.replacePrefix `TimeTravelZF.Aux
    `TimeTravelZF.Arithmetic.Certificate.Varying.TraceRules
  return if (← getEnv).contains rule then some rule else none

private partial def head (e : Expr) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  if e.getAppFn.isLambda && e.isApp then return ← head (e.getAppFn.beta e.getAppArgs)
  if e.isLet then return ← head (e.letBody!.instantiate1 e.letValue!)
  if let some c := e.getAppFn.constName? then
    if (← specialized c).isSome || (← shortcut c).isSome then return e
  if e.isAppOf ``dite && e.getAppArgs[1]!.hasFVar then return e
  if e.isAppOf ``Raw.transportTest then return e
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
  direct : Bool
  reuseCast : Bool

private def fixed (d : Data) (x : Expr) : MetaM Expr := do
  if x.containsFVar d.j.fvarId! then throwError "Varying instruction argument {x}"
  return x

private abbrev Search := StateT (Array MVarId) MetaM

private def forms (d : Data) (x : Expr) : Search Expr := do
  let ns := `TimeTravelZF.Arithmetic.Certificate.Varying.Forms
  if !x.containsFVar d.j.fvarId! then return ← mkAppM (.str ns "fixedForm") #[d.env,x]
  let tgt ← mkAppM ns #[d.env,← mkLambdaFVars #[d.j] x]
  for g in ← get do
    if (← g.getType) == tgt then return mkMVar g
  let h ← mkFreshExprMVar tgt
  modify (·.push h.mvarId!)
  return h

private def values (d : Data) (x : Expr) : Search Expr := do
  let ns := `TimeTravelZF.Arithmetic.Certificate.Varying.Values
  if !x.containsFVar d.j.fvarId! then return ← mkAppM (.str ns "fixedValue") #[d.env,x]
  let tgt ← mkAppM ns #[d.env,← mkLambdaFVars #[d.j] x]
  for g in ← get do
    if (← g.getType) == tgt then return mkMVar g
  let h ← mkFreshExprMVar tgt
  modify (·.push h.mvarId!)
  return h

private def numbers (d : Data) (x : Expr) : Search Expr := do
  let ns := `TimeTravelZF.Arithmetic.Certificate.Varying.Numbers
  if !x.containsFVar d.j.fvarId! then return ← mkAppM (.str ns "fixedNumber") #[d.env,x]
  let tgt ← mkAppM ns #[d.env,← mkLambdaFVars #[d.j] x]
  for g in ← get do
    if (← g.getType) == tgt then return mkMVar g
  let h ← mkFreshExprMVar tgt
  modify (·.push h.mvarId!)
  return h

private partial def context (d : Data) (x : Expr) : Search Expr := do
  let x := x.consumeMData.headBeta
  if !x.containsFVar d.j.fvarId! then return ← mkAppM ``Context.const #[d.env,x]
  let args := x.getAppArgs
  if x.isAppOf ``List.cons && args[1]!.containsFVar d.j.fvarId! then
    return ← mkAppM `TimeTravelZF.Arithmetic.Certificate.Varying.Forms.add
      #[← forms d args[1]!, ← context d args[2]!]
  if x.isAppOf ``List.cons then
    return ← mkAppM ``Context.add #[← fixed d args[1]!, ← context d args[2]!]
  if x.isAppOf ``List.map then
    let rule := if args[2]!.isConstOf ``F.lift then ``Context.object else ``Context.number
    return ← mkAppM rule #[← context d args[3]!]
  let tgt ← mkAppM ``Context #[d.env,← mkLambdaFVars #[d.j] x]
  if ← isDefEq (← inferType d.ctx) tgt then return d.ctx
  if let some y ← unfoldDefinition? x then return ← context d y
  throwError "Unknown varying context {x}"

/-- Recover the original proof of context equality from a cast built by
`rw` or `simp`. This only reuses a subproof of the original congruence.
The kernel still checks it against the two actual context expressions. -/
private def castProof? (e : Expr) : MetaM (Option Expr) := do
  let mut p := e
  for _ in [:8] do
    p := p.consumeMData.headBeta
    if p.isAppOf ``congrArg then
      let fn := p.getAppArgs[4]!
      if fn.isAppOf ``Der then return some p.appArg!
      if fn.isLambda && fn.bindingBody!.isAppOf ``Der then
        let ctxFn := fn.updateLambdaE! fn.bindingDomain! fn.bindingBody!.appArg!
        return some (← mkCongrArg ctxFn p.appArg!)
      return none
    if p.isAppOf ``id then
      p := p.appArg!
      continue
    let some nm := p.getAppFn.constName? | return none
    let ci ← getConstInfo nm
    let some body := ci.value? (allowOpaque := true) | return none
    p := (body.instantiateLevelParams ci.levelParams p.getAppFn.constLevels!).beta p.getAppArgs
  return none

private partial def build (d : Data) (e : Expr) : Search Expr := do
  let x ← head e
  let args := x.getAppArgs
  let c := x.getAppFn.constName!
  if let some rule ← specialized c then
    let mut ty := (← getConstInfo c).type
    let mut out := #[d.env]
    for arg in args do
      if !ty.isForall then ty ← whnf ty
      unless ty.isForall do throwError "Invalid argument of {c}"
      let dom := ty.bindingDomain!
      let nm := ty.bindingName!
      ty := ty.bindingBody!.instantiate1 arg
      if dom.isConstOf ``Ctx then
        out := out.push (← context d arg)
      else if dom.isConstOf ``Num || dom.isConstOf ``Signed.Term then
        out := out.push (← numbers d arg)
      else if dom.isAppOf ``Der then
        out := (out.push (← mkLambdaFVars #[d.j] arg)).push (← build d arg)
      else if (dom.isConstOf ``Nat && [`n,`m].contains nm) || (← isProp dom) then
        out := out.push (← mkLambdaFVars #[d.j] arg)
      else
        out := out.push (← fixed d arg)
    return ← mkAppM rule out
  if let some (rule,len) ← shortcut c then
    let lam := fun v => mkLambdaFVars #[d.j] v
    if (args.extract 2 len).any (·.containsFVar d.j.fvarId!) then
      let positional := rule.appendAfter "At"
      let general := if (← getEnv).contains positional then positional else rule.appendAfter "Terms"
      if (← getEnv).contains general then
        let inputs ← (args.extract 2 len).mapM fun v => do
          if ← isDefEq (← inferType v) (mkConst ``Nat) then
            if general == positional then values d v else fixed d v
          else numbers d v
        let rest ← (args.extract (len+1) args.size).mapM (fun v => do lam v)
        return ← mkAppM general (#[← lam args[0]!,← lam args[1]!] ++ inputs ++
          #[← context d args[len]!] ++ rest)
      if let some body ← unfoldDefinition? x then return ← build d body
    let inputs ← (args.extract 2 len).mapM (fun v => do fixed d v)
    let rest ← (args.extract (len+1) args.size).mapM (fun v => do lam v)
    return ← mkAppM rule (#[← lam args[0]!,← lam args[1]!] ++ inputs ++
      #[← context d args[len]!] ++ rest)
  if c == ``dite then
    let prop := args[1]!
    unless prop.isAppOf ``Membership.mem do throwError "Unexpected conditional {prop}"
    let c ← fixed d prop.appArg!
    let g ← context d prop.appFn!.appArg!
    let ty ← whnf args[0]!
    let pars := ty.getAppArgs
    let lam := fun v => mkLambdaFVars #[d.j] v
    let arm (positive : Bool) : Search Expr := do
      let p ← lam (if positive then prop else mkNot prop)
      let domain ← mkAppM ``Subtype #[p]
      let h ← mkAppM ``Context.pull #[d.ctx,p]
      let subEnv := (← inferType h).getAppArgs[2]!
      withLocalDeclD `z domain fun z => do
        let val ← mkAppM ``Subtype.val #[z]
        let proof ← mkAppM ``Subtype.property #[z]
        let f := args[if positive then 3 else 4]!.replaceFVar d.j val
        build ⟨subEnv,z,h,d.direct,d.reuseCast⟩ (mkApp f proof)
    return ← mkAppM ``decideContext #[c,g,← lam pars[0]!,← lam pars[1]!,← lam pars[2]!,
      ← lam args[2]!,← lam args[3]!,← lam args[4]!,← arm true,← arm false]
  if c == ``Raw.transportTest then
    let lam := fun v => mkLambdaFVars #[d.j] v
    let rest ← (args.extract 10 args.size).mapM (fun p => do lam p)
    return ← mkAppM ``RawCode.family (#[d.env,← lam args[1]!,← lam args[0]!,
      ← fixed d args[2]!,← fixed d args[3]!,← fixed d args[4]!,← fixed d args[5]!,
      ← lam args[6]!,← lam args[7]!,← fixed d args[8]!,← fixed d args[9]!] ++ rest)
  if c == ``Eq.mpr || c == ``Eq.mp then
    let some (_,lhs,rhs) := (← inferType args[2]!).eq? | throwError "Expected equality"
    let (lhs,rhs) := if c == ``Eq.mpr then (lhs,rhs) else (rhs,lhs)
    let eq ← if c == ``Eq.mpr then pure args[2]! else mkEqSymm args[2]!
    let lhs ← whnf lhs
    let rhs ← whnf rhs
    unless lhs.isAppOf ``Der && rhs.isAppOf ``Der do throwError "Unexpected cast {lhs} {rhs}"
    let a := lhs.getAppArgs
    let b := rhs.getAppArgs
    let lam := fun v => mkLambdaFVars #[d.j] v
    let goal ← mkForallFVars #[d.j] (← mkEq a[2]! b[2]!)
    let recover : MetaM (Option Expr) := do
      unless d.reuseCast do return none
      let some pr ← castProof? args[2]! | return none
      let pr ← if c == ``Eq.mpr then pure pr else mkEqSymm pr
      let pf ← lam pr
      if ← isDefEq (← inferType pf) goal then return some pf
      return none
    let h ← match ← recover with
      | some pf => pure pf
      | none => do
        let h ← mkFreshExprMVar goal
        modify (·.push h.mvarId!)
        pure h
    return ← mkAppM ``transport #[← lam a[0]!,← lam a[1]!,← lam a[2]!,← lam b[2]!,
      ← lam eq,← lam args[3]!,h,← build d args[3]!]
  let child (i : Nat) := build d args[args.size-i]!
  let ns := `TimeTravelZF.Arithmetic.Certificate.Varying.Forms
  if c == ``Der.instanceN && args[4]!.containsFVar d.j.fvarId! then
    let p ← forms d args[3]!
    let i ← numbers d args[4]!
    let q ← forms d (← mkAppM ``F.instN #[args[3]!,args[4]!])
    return ← mkAppM (.str ns "atNumber") #[p,i,q,← child 1]
  if c == ``Der.least && args[4]!.containsFVar d.j.fvarId! then
    let p ← forms d args[3]!
    let i ← numbers d args[4]!
    let q ← forms d (← mkAppM ``F.instN #[args[3]!,args[4]!])
    let r ← forms d (← mkAppM ``leastNumber #[args[3]!])
    return ← mkAppM (.str ns "leastAt") #[p,i,q,r]
  if c == ``Der.instanceAt && args[4]!.containsFVar d.j.fvarId! then
    let p ← forms d args[3]!
    let i ← values d args[4]!
    let q ← forms d (← mkAppM ``F.inst #[args[3]!,args[4]!])
    return ← mkAppM (.str ns "atIndex") #[p,i,q,← child 1]
  if [``Der.cover,``Der.commonRoof].contains c &&
      (args.extract 3 5).any (·.containsFVar d.j.fvarId!) then
    return ← mkAppM (.str ns c.getString!) #[← values d args[3]!,← values d args[4]!]
  if c == ``Der.least && args[3]!.containsFVar d.j.fvarId! then
    let p := args[3]!
    let i ← fixed d args[4]!
    let q ← mkAppM ``F.instN #[p,i]
    let r ← mkAppM ``leastNumber #[p]
    return ← mkAppM (.str ns "least") #[← forms d p,i,← forms d q,← forms d r]
  if c == ``Der.clash && args[3]!.containsFVar d.j.fvarId! then
    return ← mkAppM (.str ns "clash") #[← forms d args[3]!]
  if d.direct && [``Der.keep,``Der.cut,``Der.split,``Der.unpack,``Der.doubleNeg,``Der.instanceAt,
      ``Der.instanceN,``Der.witness,``Der.witnessN].contains c then
    let arity := if [``Der.split,``Der.unpack,``Der.instanceAt,``Der.instanceN].contains c then 2 else 1
    let count := if c == ``Der.keep then 0 else if c == ``Der.instanceAt || c == ``Der.instanceN then 1 else arity
    let varying := (args.extract 3 (3+count)).any (·.containsFVar d.j.fvarId!)
    let mut params := #[d.env]
    for i in [:args.size] do
      let p ← if i >= 3 && i < 3+arity && c != ``Der.keep && !(varying && i < 3+count) then fixed d args[i]!
              else mkLambdaFVars #[d.j] args[i]!
      params := params.push p
    if varying then
      for i in [3:3+count] do params := params.push (← forms d args[i]!)
      if c == ``Der.instanceN then
        params := params.push (← forms d (← mkAppM ``F.instN #[args[3]!,args[4]!]))
      if c == ``Der.instanceAt then
        params := params.push (← forms d (← mkAppM ``F.inst #[args[3]!,args[4]!]))
    if c == ``Der.keep then params := params.push (← context d args[3]!)
    if c == ``Der.cut || c == ``Der.split then params := params.push (← child 2)
    params := params.push (← child 1)
    let target := if varying then `TimeTravelZF.Arithmetic.Certificate.Varying.Flexible
                  else `TimeTravelZF.Arithmetic.Certificate.Varying.Direct
    return ← mkAppM (.str target c.getString!) params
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
  if [``Der.calculate,``Der.nonzero,``Der.rowEq].contains c then
    if (args.extract 3 (2+arity)).any (·.containsFVar d.j.fvarId!) then
      let e ← mkAppM ``Calculation.erase #[args[if c == ``Der.rowEq then 7 else 2+arity]!]
      let mut inputs := #[← numbers d args[3]!]
      if c != ``Der.nonzero then inputs := inputs.push (← numbers d args[4]!)
      if c == ``Der.rowEq then inputs := inputs.push (← values d args[5]!)
      return ← mkAppM (.str ns c.getString!) (inputs.push (← mkLambdaFVars #[d.j] e))
    let fields ← (args.extract 3 (2+arity)).mapM (fun v => do fixed d v)
    let e ← mkAppM ``Calculation.erase #[args[if c == ``Der.rowEq then 7 else 2+arity]!]
    return ← mkAppM (.str ``UniformTree c.getString!) (#[d.env] ++ fields ++ #[← mkLambdaFVars #[d.j] e])
  if [``Der.bankSupply,``Der.rowDown,``Der.rowUp,``Der.predCases,``Der.makeGap,``Der.readGap].contains c &&
      (args.extract 3 (3+arity)).any (·.containsFVar d.j.fvarId!) then
    let args ← (args.extract 3 (3+arity)).mapM fun v => do
      if ← isDefEq (← inferType v) (mkConst ``Nat) then values d v else numbers d v
    return ← mkAppM (.str ns c.getString!) args
  let fields ← (args.extract 3 (3+arity)).mapM (fun v => do fixed d v)
  return ← mkAppM ``UniformTree.constant #[d.env,mkAppN (mkConst treeName) fields]

private def run (h : Syntax) (direct : Bool) (reuseCast := false) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  unless tgt.isAppOf ``UniformTree do throwError "Expected UniformTree"
  let args := tgt.getAppArgs
  let ctx ← getFVarId h
  let (pr,gs) ← withLocalDeclD `j args[1]! fun j => do
    let t := (mkApp args[3]! j).headBeta
    unless t.isAppOf ``Der.erase do throwError "Expected an erasure, got {t.getAppFn}"
    (build ⟨args[2]!,j,mkFVar ctx,direct,reuseCast⟩ t.appArg!).run #[]
  unless ← isDefEq (← inferType pr) tgt do throwError "Result mismatch"
  goal.assign pr
  replaceMainGoal gs.toList

elab "vary_tree " h:ident : tactic => run h false
elab "direct_tree " h:ident : tactic => run h true

elab "replay_tree " h:ident : tactic => run h true true

end BuildTree
end TimeTravelZF.Arithmetic.Certificate.Varying
