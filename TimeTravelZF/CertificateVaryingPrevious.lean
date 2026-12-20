import TimeTravelZF.CertificateVaryingGraphs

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

namespace TraceRules.Trace
variable {p o : Nat} {q : Num}

open Aux.Trace
variable {op : Op} {i₁ i₂ : Num} {T S : I → Num}

variable {W : I → Tree}



open Aux.Trace.Op
variable {X Y : Nat}
set_option maxHeartbeats 240000

variable (env : I → Fin n → Nat) (a b : I → Nat)

theorem _root_.TimeTravelZF.Arithmetic.Certificate.Varying.TraceRules.Rows.fromSucc
    (x y : Nat) (h : Context env G) (t : Numbers env T)
    (hi : ∀ j, width (T j) ≤ b j) (hx : ∀ j, x < a j) (hy : ∀ j, y < a j)
    (l : ∀ j, represents (T j) x ∈ G j) (r : ∀ j, represents (.succ (T j)) y ∈ G j)
    (bad : ∀ j, (Aux.Rows.successor y x).neg ∈ G j) :
    UniformTree env (fun j =>
      (Aux.Rows.fromSucc (hi j) (hx j) (hy j) (l j) (r j) (bad j)).erase) := by
  replay_tree h
  all_goals first
    | code_rows t
    | simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]
      code_rows t

theorem _root_.TimeTravelZF.Arithmetic.Certificate.Varying.TraceRules.Rows.toSucc
    (x y : Nat) (h : Context env G) (t : Numbers env T)
    (hi : ∀ j, width (T j) ≤ b j) (hx : ∀ j, x < a j) (hy : ∀ j, y < a j)
    (l : ∀ j, represents (T j) x ∈ G j) (r : ∀ j, Aux.Rows.successor y x ∈ G j)
    (bad : ∀ j, (represents (.succ (T j)) y).neg ∈ G j) :
    UniformTree env (fun j =>
      (Aux.Rows.toSucc (hi j) (hx j) (hy j) (l j) (r j) (bad j)).erase) := by
  replay_tree h
  all_goals first
    | code_rows t
    | simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]
      code_rows t

theorem Op.previous (x y z : Nat) (_h : Context env G)
    (t : Numbers env T) (s : Numbers env S) (o : Aux.Trace.Op)
    (hy : ∀ j, y < a j) (hz : ∀ j, z < a j)
    (ih : ∀ j, (o.failure (T j) (S j) x).neg ∈ G j)
    (u : ∀ j, represents (T j) x ∈ G j) (v : ∀ j, represents (S j) y ∈ G j)
    (w : ∀ j, represents (o.result (T j) (S j)) z ∈ G j)
    (bad : ∀ j, (o.rel.test x y z).neg ∈ G j) :
    UniformTree env (fun j => (Aux.Trace.Op.previous (o := o) (m := b j)
      (hy j) (hz j) (ih j) (u j) (v j) (w j) (bad j)).erase) := by
  replay_tree _h
  all_goals first
    | trace_rows t,s
    | simp only [inst,rename,renameRep,Aux.Trace.Relation.renameTest,
        ZF.push_zero,ZF.push_succ,ZF.up_zero,ZF.up_succ,id_eq]
      trace_rows t,s

theorem Op.supplyStart (x z : Nat) (h : Context env G)
    (t : Numbers env T) (o : Aux.Trace.Op)
    (hp : ∀ j, width (T j) ≤ b j) (hx : ∀ j, x < a j) (hz : ∀ j, z < a j)
    (u : ∀ j, represents (T j) x ∈ G j)
    (w : ∀ j, represents (o.origin (T j)) z ∈ G j)
    (bad : ∀ j, (o.start x z).neg ∈ G j) :
    UniformTree env (fun j => (Aux.Trace.Op.supplyStart (o := o)
      (hp j) (hx j) (hz j) (u j) (w j) (bad j)).erase) := by
  cases o <;> replay_tree h
  all_goals first
    | code_rows t
    | solve | simp only [instN,substFailure]; exact t.failure
    | simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,ZF.up_zero,ZF.up_succ,id_eq]
      code_rows t

theorem Op.baseCase (x : Nat) (h : Context env G)
    (t : Numbers env T) (s : Numbers env S) (o : Aux.Trace.Op)
    (hp : ∀ j, width (T j) ≤ b j) (hi : ∀ j, width (S j) ≤ b j)
    (hx : ∀ j, x < a j) (eq : ∀ j, numEq (S j) .zero ∈ G j)
    (bad : ∀ j, o.failure (T j) (S j) x ∈ G j) :
    UniformTree env (fun j => (Aux.Trace.Op.baseCase (o := o)
      (hp j) (hi j) (hx j) (eq j) (bad j)).erase) := by
  replay_tree h
  all_goals first
    | trace_rows t,s
    | simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]
      trace_rows t,s


end TraceRules.Trace
end TimeTravelZF.Arithmetic.Certificate.Varying