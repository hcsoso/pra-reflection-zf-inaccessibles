import TimeTravelZF.CertificateVaryingNumber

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

variable {T : I → Num}
theorem readArgument (a b : I → Nat) (x : Nat) (y : Values env K) (t : Numbers env T)
    (h : Context env G)
    (hx : ∀ j, x < a j) (hy : ∀ j, K j < a j)
    (arg : ∀ j, represents (T j) (K j) ∈ G j) (p : ∀ j, sameAt x (K j) ∈ G j)
    (bad : ∀ j, (represents (T j) x).neg ∈ G j) :
    UniformTree env (fun j =>
      (readVariable (m := b j) (hx j) (hy j) (arg j) (p j) (bad j)).erase) := by
  direct_tree h
  all_goals try intro j; simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]
  · exact (t.row (Values.const 0)).and (y.next.same (Values.const 0))
  · exact t.row (Values.const 0)
  · exact y.next.same (Values.const 0)
  · exact (t.row (Values.const 0)).and (Forms.const _)
  · simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]
    exact (t.row (Values.const 0)).and (Forms.const _)
  · exact (Values.const 0).same y.next
  · exact y.next
  · exact ((Values.const 0).same y.next).neg

set_option maxHeartbeats 450000 in
theorem giveArgument (a b : I → Nat) (x : Nat) (y : Values env K) (t : Numbers env T)
    (h : Context env G)
    (hi : ∀ j, width (T j) ≤ b j) (hx : ∀ j, x < a j) (hy : ∀ j, K j < a j)
    (arg : ∀ j, represents (T j) (K j) ∈ G j) (p : ∀ j, represents (T j) x ∈ G j)
    (bad : ∀ j, (sameAt x (K j)).neg ∈ G j) :
    UniformTree env (fun j =>
      (giveVariable (hi j) (hx j) (hy j) (arg j) (p j) (bad j)).erase) := by
  direct_tree h
  all_goals
    try
      intro j
      first
      | solve | apply sameTail; simp only [instN,substN,substFailure,inst,rename,renameSameAt,
          ZF.push_zero,ZF.push_succ,id_eq] <;> rfl
      | simp only [List.map_cons]
  · exact (t.row (Values.const 0)).and (Forms.const _)
  · exact t.row (Values.const 0)
  · exact (t.row (Values.const 0)).and (y.next.next.same (Values.const 0))
  · exact y.next.next.same (Values.const 0)
  · exact y.next.next
  · exact t.failure
  · exact t
  · simp only [instN,substFailure]; exact t.failure
  · exact ((t.row (Values.const 1)).and
      ((t.row (Values.const 0)).and (Forms.const _))).ex
  · simp only [inst,rename,renameSameAt]
    exact ((t.row (Values.const 2)).and
      ((t.row (Values.const 0)).and (Forms.const _))).ex
  · exact (t.row (Values.const 2)).and ((t.row (Values.const 0)).and (Forms.const _))
  · simp only [inst,rename,renameSameAt]
    exact (t.row (Values.const 1)).and ((t.row (Values.const 0)).and (Forms.const _))
  · exact t.row (Values.const 1)
  · exact (t.row (Values.const 0)).and (Forms.const _)

end TimeTravelZF.Arithmetic.Certificate.Varying