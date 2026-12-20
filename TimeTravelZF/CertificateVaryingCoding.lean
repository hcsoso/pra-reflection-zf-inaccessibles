import TimeTravelZF.CertificateVaryingArithmetic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Varying
open Program Stopping Coding PRLogic
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open ArithTransfer Rows
open Source.Quote (addr)
open Traversal (Rules)
open Aux.Union (tail)
variable {n m k : Nat} {Γ : Ctx} {A B : Signed.Formula} {f : Rules}
open Scan (cons)
open Scan.MP (fstNode sndNode)
open TreeScan.Travel.Inputs
open TupleCode (call first rest firstEval restEval predEval binaryEval)
open Pattern (eval consEval numeralEval)
open Traversal (choose select)
variable {d : Bool} {ρ : Fin n → Nat} {x y z : Term n} {s a b : Nat}
open AddressCode (ctxCode extend one oneEq quoted quotedValue cell cellEq label labelEq pairEq unpack unpackEq)
variable {C D : F} {u v : Tree} {w l r : Term n}

open Descend
open Der (openBoth)
open AddressCode (liftO liftN liftOEq liftNEq pack packValue witness witnessEq witnessN witnessNEq)
variable {Δ : Ctx} {t : Tree}
open F Relation
variable {i : Num}

open BinderCode
variable {I : Type} {env : I → Fin n → Nat} {G H : I → Ctx} {U V : I → Tree}

open Der

open Agreement
variable {P Q : I → F} {K : I → Nat}

variable {L M : I → Nat}

variable {T S : I → Num}

theorem Numbers.gap (a : Numbers env T) (b : Numbers env S) :
    Forms env (fun j => Aux.gap (T j) (S j)) :=
  ((a.shifted.add (Numbers.const (.succ (.var 0)))).equal b.shifted).exN

theorem Numbers.lowerRow (a : Numbers env T) (x : Nat) :
    Forms env (fun j => Aux.lowerRow (T j) x) :=
  (((Numbers.const (.var 0)).less a.shifted).and (Forms.const (.row (.var 0) x))).exN

theorem Numbers.supply (a : Numbers env T) (x : Nat) :
    Forms env (fun j => Aux.supply (T j) x) :=
  ((Forms.const (.mem 0 (x+1))).and (a.row (Values.const 0))).ex

open Aux.Trace
theorem Numbers.result (o : Op) (p : Numbers env T) (i : Numbers env S) :
    Numbers env (fun j => o.result (T j) (S j)) := by
  cases o
  · exact p.add i
  · exact p.mul i

theorem Numbers.origin (o : Op) (p : Numbers env T) :
    Numbers env (fun j => o.origin (T j)) := by
  cases o
  · exact p
  · exact Numbers.const .zero

theorem Numbers.update (o : Op) (p : Numbers env T) (i : Numbers env S) :
    Numbers env (fun j => o.update (T j) (S j)) := by
  cases o
  · exact i.succ
  · exact i.add p

theorem Numbers.traceFailure (o : Op) (p : Numbers env T) (i : Numbers env S) (x : Nat) :
    Forms env (fun j => o.failure (T j) (S j) x) :=
  (p.representative (Values.fixedValue env x)).and
    (((i.representative (Values.fixedValue env 1)).and
      (((Numbers.result o p i).representative (Values.fixedValue env 0)).and
        (Forms.fixedForm env (o.rel.test (x+2) 1 0).neg))).ex.ex)

namespace CodingProof
open Lean Meta Elab Tactic

private partial def numProof (env j : Expr) (inputs : Array Expr) (x : Expr) : MetaM Expr := do
  let x := x.consumeMData.headBeta
  if !x.containsFVar j.fvarId! then return ← mkAppM ``Numbers.fixedNumber #[env,x]
  for pr in inputs do
    let src := (← inferType pr).appArg!
    if x == mkApp src j then return pr
  let sub := numProof env j inputs
  let a := x.getAppArgs
  if x.isAppOf ``Op.origin then return ← mkAppM ``Numbers.origin #[a[0]!,← sub a[1]!]
  for (k,r) in [(``Op.result,``Numbers.result),(``Op.update,``Numbers.update)] do
    if x.isAppOf k then return ← mkAppM r #[a[0]!,← sub a[1]!,← sub a[2]!]
  if x.isAppOf ``Signed.Term.succ then return ← mkAppM ``Numbers.succ #[← sub a[0]!]
  if x.isAppOf ``Signed.Term.add then return ← mkAppM ``Numbers.add #[← sub a[0]!,← sub a[1]!]
  if x.isAppOf ``Signed.Term.mul then return ← mkAppM ``Numbers.mul #[← sub a[0]!,← sub a[1]!]
  if x.isAppOf ``subTerm && a[0]!.isConstOf ``nextVar then
    return ← mkAppM ``Numbers.shifted #[← sub a[1]!]
  throwError "Unrecognized numerical input {x}"

private partial def formProof (env j : Expr) (inputs : Array Expr) (x : Expr) : MetaM Expr := do
  let x := x.consumeMData.headBeta
  if !x.containsFVar j.fvarId! then return ← mkAppM ``Forms.fixedForm #[env,x]
  let sub := formProof env j inputs
  let num := numProof env j inputs
  let a := x.getAppArgs
  for (k,r) in [(``F.ex,``Forms.ex),(``F.exN,``Forms.exN),(``F.neg,``Forms.neg)] do
    if x.isAppOf k then return ← mkAppM r #[← sub a[0]!]
  for (k,r) in [(``F.conj,``Forms.and),(``F.iff,``Forms.iff),(``F.imp,``Forms.imp)] do
    if x.isAppOf k then return ← mkAppM r #[← sub a[0]!,← sub a[1]!]
  for (k,r) in [(``F.numEq,``Numbers.equal),(``F.lt,``Numbers.less),(``Aux.gap,``Numbers.gap)] do
    if x.isAppOf k then return ← mkAppM r #[← num a[0]!,← num a[1]!]
  if x.isAppOf ``Op.failure then
    return ← mkAppM ``Numbers.traceFailure #[a[0]!,← num a[1]!,← num a[2]!,a[3]!]
  if x.isAppOf ``Rows.failure then return ← mkAppM ``Numbers.failure #[← num a[0]!]
  for (k,r) in [(``Aux.lowerRow,``Numbers.lowerRow),(``Aux.supply,``Numbers.supply)] do
    if x.isAppOf k then return ← mkAppM r #[← num a[0]!,a[1]!]
  if x.isAppOf ``F.row || x.isAppOf ``Rows.represents then
    let pos ← mkAppM ``Values.fixedValue #[env,a[1]!]
    let rule := if x.isAppOf ``F.row then ``Numbers.row else ``Numbers.representative
    return ← mkAppM rule #[← num a[0]!,pos]
  throwError "Unrecognized row formula {x}"

private def solveRows (hs : Array Syntax) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  unless tgt.isAppOf ``Numbers || tgt.isAppOf ``Forms do throwError "Expected a coding goal"
  let args := tgt.getAppArgs
  let inputs ← hs.mapM fun h => return mkFVar (← getFVarId h)
  let rule := if tgt.isAppOf ``Numbers then numProof else formProof
  let proof ← withLocalDeclD `j args[1]! fun j =>
    rule args[2]! j inputs (mkApp args[3]! j)
  unless ← isDefEq (← inferType proof) tgt do throwError "Coding result mismatch"
  goal.assign proof
  replaceMainGoal []

elab "code_rows " h:ident : tactic => solveRows #[h]
elab "trace_rows " hs:ident,+ : tactic => solveRows (hs.getElems.map (·.raw))

end CodingProof
end TimeTravelZF.Arithmetic.Certificate.Varying