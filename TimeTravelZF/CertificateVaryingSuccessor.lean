import TimeTravelZF.CertificateVaryingLaw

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
set_option maxHeartbeats 500000

theorem toSuccessor (a b : I → Nat) (x : Nat) (t : Numbers env T) (h : Context env G)
    (hi : ∀ j, width (T j) ≤ b j) (hx : ∀ j, 0 < a j) (hy : ∀ j, x < a j)
    (l : ∀ j, represents (T j) 0 ∈ G j) (s : ∀ j, Rows.successor x 0 ∈ G j)
    (bad : ∀ j, (represents (.succ (T j)) x).neg ∈ G j) :
    UniformTree env (fun j =>
      (toSucc (hi j) (hx j) (hy j) (l j) (s j) (bad j)).erase) := by
  direct_tree h
  all_goals
    first
    | code_rows t
    | solve | intro j; apply sameTail
              simp only [inst,F.iff,imp,alternative,rename,renameBelongs,renameSameAt,
                ZF.push_zero,ZF.push_succ,id_eq] <;> rfl
    | simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]
      code_rows t

theorem fromSuccessor (a b : I → Nat) (x : Nat) (t : Numbers env T) (h : Context env G)
    (hi : ∀ j, width (T j) ≤ b j) (hx : ∀ j, 0 < a j) (hy : ∀ j, x < a j)
    (l : ∀ j, represents (T j) 0 ∈ G j) (r : ∀ j, represents (.succ (T j)) x ∈ G j)
    (bad : ∀ j, (Rows.successor x 0).neg ∈ G j) :
    UniformTree env (fun j =>
      (fromSucc (hi j) (hx j) (hy j) (l j) (r j) (bad j)).erase) := by
  direct_tree h
  all_goals
    first
    | code_rows t
    | solve | intro j; apply sameTail
              simp only [inst,F.iff,imp,alternative,rename,renameBelongs,renameSameAt,
                ZF.push_zero,ZF.push_succ,id_eq] <;> rfl
    | simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]
      code_rows t

end TimeTravelZF.Arithmetic.Certificate.Varying