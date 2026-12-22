import TimeTravelZF.CertificateSessionMinimumBudgetLaws
import Lean.Elab.Tactic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
open Program PRLogic

def recurse {f : Slot 2 → Program 1} {g : Slot 2 → Program 3} (a : Head f) (b : Head g) :
    Head (fun S => Program.recNat (f S) (g S)) := by
  refine (a.pair b).map ?_
  intro S T _ e
  rw [S.recCode _ _ (by trivial),T.recCode _ _ (by trivial),e.1,e.2]

def fixedVector {m j : Nat} (v : Arguments m j) : Vector (fun _ => v) := by
  induction j with
  | zero =>
    cases v
    exact nil
  | succ j ih =>
    cases v with
    | cons f xs => exact consArg (constant f) (ih xs)

def recurseFixed (f : Program 0) {g : Slot 2 → Program 2} (b : Head g) :
    Head (fun S => Program.recNat f (g S)) := by
  refine ((size (peak f)).pair ((constant f).pair b)).map ?_
  intro S T h e
  have lt : peak f < T.arity := h.arity ▸ e.1
  rw [S.recCode _ _ (belowRec e.1),T.recCode _ _ (belowRec lt),e.2.1,e.2.2]

namespace Derive
open Lean Meta Elab Tactic

private def leaf (e : Expr) : MetaM Expr := do
  let t ← inferType e
  if t.isAppOf ``Arguments then return ← mkAppM ``fixedVector #[e]
  if t.isAppOf ``Program then return ← mkAppM ``constant #[e]
  if t.isAppOf ``PRLogic.Term then return ← mkAppM ``expression #[e]
  if t.isAppOf ``PRLogic.Formula then return ← mkAppM ``fixedLaw #[e]
  throwError "No constant rule for {e} of type {t}"

private def rule (e : Name) : Option (Name × Nat) :=
  if e == ``Program.comp then some (``Shared.compose,2) else
  if e == ``Arguments.cons then some (``Shared.consArg,2) else
  if e == ``Program.recNat then some (``Shared.recurse,2) else
  if e == ``Program.apply₁ then some (``Shared.apply1,2) else
  if e == ``Program.apply₂ then some (``Shared.apply2,3) else
  if e == ``Program.apply₃ then some (``Shared.apply3,4) else
  if e == ``Program.ifOne then some (``Shared.choose,3) else
  if e == ``Program.ifLt then some (``Shared.lt,4) else
  if e == ``PRLogic.Term.unary then some (``Shared.term1,2) else
  if e == ``PRLogic.Term.binary then some (``Shared.term2,3) else
  if e == ``PRLogic.Term.ternary then some (``Shared.term3,4) else
  if e == ``PRLogic.Formula.eq then some (``Shared.eqLaw,2) else
  if e == ``PRLogic.Formula.conj then some (``Shared.conjLaw,2) else
  if e == ``PRLogic.Formula.imp then some (``Shared.impLaw,2) else
  none

private partial def build (cache : IO.Ref (Std.HashMap Expr Expr)) (s : Expr) (known : Array (Expr × Expr)) (raw : Expr) : MetaM Expr :=
  withIncRecDepth do
    let e := raw.consumeMData.headBeta
    if let some p := (← cache.get)[e]? then return p
    unless e.containsFVar s.fvarId! do return ← leaf e
    for (x,p) in known do
      if e == x then return p
    if e.isAppOf ``Slot.marker && e.appArg! == mkApp2 (mkConst ``Slot.arity) (mkNatLit 2) s then
      return mkConst ``scanner
    if e.isAppOfArity ``Program.recNat 3 then
      if (← isDefEq e.getAppArgs[0]! (mkNatLit 0)) && !e.appFn!.appArg!.containsFVar s.fvarId! then
        return ← mkAppM ``recurseFixed #[e.appFn!.appArg!, ← build cache s known e.appArg!]
    if let some (op,n) := rule (e.getAppFn.constName?.getD .anonymous) then
      let args := e.getAppArgs
      let children ← (args.extract (args.size - n) args.size).mapM (build cache s known)
      let result ← mkAppM op children
      cache.modify (·.insert e result)
      return result
    if e.isAppOf ``PRLogic.Term.app then
      let mut xs := e.appArg!
      let mut args := #[e.appFn!.appArg!]
      for _ in [:3] do
        if xs.isLambda && xs.bindingBody!.isApp && xs.bindingBody!.appArg! == mkBVar 0 &&
            !xs.bindingBody!.appFn!.hasLooseBVars then
          xs := xs.bindingBody!.appFn!
        unless xs.isAppOf ``Fin.cases do break
        args := args.push xs.appFn!.appArg!
        xs := xs.appArg!
      let op := match args.size with
        | 2 => ``Shared.term1
        | 3 => ``Shared.term2
        | 4 => ``Shared.term3
        | _ => .anonymous
      if op != .anonymous then return ← mkAppM op (← args.mapM (build cache s known))
    if let .letE _ _ v b _ := e then return ← build cache s known (b.instantiate1 v)
    if e.isAppOf ``TimeTravelZF.Aux.Replay.Numeric.Internal.TreeScan.Travel.Inputs.Test.term then
      let x ← whnf e.appArg!
      unless x.containsFVar s.fvarId! do return ← leaf (mkApp e.appFn! x)
    if e.isAppOf ``TimeTravelZF.Aux.Replay.Numeric.Internal.TreeScan.Travel.Inputs.Test.pack ||
       e.isAppOf ``TimeTravelZF.Aux.Replay.Numeric.Internal.TreeScan.Travel.Inputs.Test.term then
      let r ← whnf e
      unless r == e do return ← build cache s known r
    if let some reduced ← unfoldDefinition? e true then
      return ← build cache s known reduced
    let r ← whnf e
    unless r == e do return ← build cache s known r
    throwError "Missing shared-channel rule for {e}"

private def body (s t : Expr) : MetaM Expr := do
  unless t.isAppOf ``Head || t.isAppOf ``Item || t.isAppOf ``Law do
    throwError "Expected Head, Item or Law, got {t}"
  return (mkApp t.appArg! s).headBeta

elab "derive_shared" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    withLocalDeclD `s (mkApp (mkConst ``Slot) (mkNatLit 2)) fun s => do
      let mut known := #[]
      for a in ← getLCtx do
        if a.type.isAppOf ``Head || a.type.isAppOf ``Item || a.type.isAppOf ``Law then
          known := known.push (← body s a.type, a.toExpr)
      let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
      let p ← build cache s known (← body s t)
      unless ← isDefEq (← inferType p) t do throwError "Constructed width has incompatible type"
      g.assign p
      replaceMainGoal []

end Derive
end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared