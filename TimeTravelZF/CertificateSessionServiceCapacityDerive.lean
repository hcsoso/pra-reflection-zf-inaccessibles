import TimeTravelZF.CertificateLoadCapacity

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded

namespace ServiceCapacity
private theorem left {a b d : Nat} (h : max a b ≤ d) : a ≤ d := (Nat.max_le.mp h).1
private theorem right {a b d : Nat} (h : max a b ≤ d) : b ≤ d := (Nat.max_le.mp h).2

private def baseWidth (k : Nat) := (loadCapacity k).width

private theorem load (k : Nat) (S : Slot 2) (h : baseWidth k ≤ S.arity) : LoadRoom k S :=
  (loadCapacity k).fits S h

private theorem seed (k : Nat) (S : Slot 2) (h : baseWidth k ≤ S.arity) : SeedRoom k S :=
  (load k S h).toSeedRoom

namespace Derive
open Lean Meta Elab Tactic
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
  if target.isAppOfArity ``LoadRoom 2 || target.isAppOfArity ``SeedRoom 2 then
    let k := target.appFn!.appArg!
    let use := if target.isAppOfArity ``LoadRoom 2 then ``load else ``seed
    return ⟨mkApp (mkConst ``baseWidth) k, mkApp (mkApp2 (mkConst use) k S)⟩
  -- The two alternatives of each request, callback and pair direction
  -- are measured separately and combined by the enumeration recursor.
  if let .forallE binder (.const name []) body bi := target then
    let ind ← getConstInfoInduct name
    let [a,b] := ind.ctors | throwError "expected a binary enumeration, got {name}"
    let motive := Expr.lam binder (mkConst name) body bi
    let recursor := mkApp (mkConst (name ++ `rec) [.zero]) motive
    let one ← plan S arity (body.instantiate1 (mkConst a))
    let two ← plan S arity (body.instantiate1 (mkConst b))
    return pair arity ⟨one.width, fun h => mkApp recursor (one.prove h)⟩ two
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

elab "derive_service_capacity" : tactic => do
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
end ServiceCapacity
end TimeTravelZF.Arithmetic.Certificate.Parameter
