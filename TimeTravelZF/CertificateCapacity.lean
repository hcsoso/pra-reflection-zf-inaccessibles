import TimeTravelZF.CertificatePolicyPorts
import Lean.Elab.Tactic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter

/-- A finite arity sufficient for every slot satisfying a family of width checks. -/
structure Capacity (P : Slot 2 → Prop) where
  width : Nat
  fits : ∀ S : Slot 2, width ≤ S.arity → P S

namespace Capacity

def combine {P Q : Slot 2 → Prop} (a : Capacity P) (b : Capacity Q) :
    Capacity (fun S => P S ∧ Q S) where
  width := max a.width b.width
  fits S h := ⟨a.fits S (Nat.max_le.mp h).1, b.fits S (Nat.max_le.mp h).2⟩

private theorem left {a b d : Nat} (h : max a b ≤ d) : a ≤ d := (Nat.max_le.mp h).1
private theorem right {a b d : Nat} (h : max a b ≤ d) : b ≤ d := (Nat.max_le.mp h).2

namespace Derive
open Lean Meta Elab Tactic

/-- Each leaf must be a strict bound on the slot arity. The constructor
tree and the two projections below produce ordinary proof terms. -/
private structure Plan where
  width : Expr
  prove : Expr → Expr

private def pair (arity : Expr) (a b : Plan) : Plan where
  width := mkApp2 (mkConst ``Nat.max) a.width b.width
  prove h := mkApp (a.prove (mkApp4 (mkConst ``left) a.width b.width arity h))
    (b.prove (mkApp4 (mkConst ``right) a.width b.width arity h))

private partial def plan (S arity target : Expr) : MetaM Plan := do
  if target.isAppOfArity ``LT.lt 4 then
    let bound := target.getAppArgs[2]!
    unless target.appArg! == arity && !bound.containsFVar S.fvarId! do
      throwError "expected a slot-independent lower bound in {target}"
    return ⟨mkApp (mkConst ``Nat.succ) bound, id⟩
  let .const name levels := target.getAppFn
    | throwError "expected a width structure, got {target}"
  let ind ← getConstInfoInduct name
  let [ctor] := ind.ctors | throwError "expected one constructor for {name}"
  let head := mkAppN (mkConst ctor levels) target.getAppArgs
  forallTelescope (← inferType head) fun fields _ => do
    let mut result : Plan := ⟨mkNatLit 0, fun _ => head⟩
    for field in fields do
      result := pair arity result (← plan S arity (← inferType field))
    return result

elab "derive_capacity" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``Capacity 1 do
      throwError "expected Capacity, got {target}"
    let P := target.appArg!
    withLocalDeclD `S (mkApp (mkConst ``Slot) (mkNatLit 2)) fun S => do
      let arity := mkApp2 (mkConst ``Slot.arity) (mkNatLit 2) S
      let p ← plan S arity (mkApp P S).headBeta
      let bound ← mkAppM ``LE.le #[p.width, arity]
      withLocalDeclD `h bound fun h => do
        let proof ← mkLambdaFVars #[S,h] (p.prove h)
        let result := mkApp3 (mkConst ``Capacity.mk) P p.width proof
        check result
        goal.assign result
        replaceMainGoal []

end Derive
end Capacity
end TimeTravelZF.Arithmetic.Certificate.Parameter