import TimeTravelZF.CertificateVaryingAgree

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
set_option maxHeartbeats 75000

theorem successorTree (n m : I → Nat) (a b x : Nat) (i : Num) (h : Context env G)
    (hi : ∀ j, width i ≤ m j) (ha : ∀ j, a < n j) (hb : ∀ j, b < n j)
    (hx : ∀ j, x < n j) (l : ∀ j, F.row i a ∈ G j) (r : ∀ j, F.row (.succ i) b ∈ G j)
    (e : ∀ j, sameAt x a ∈ G j) (t : ∀ j, (successor b x).neg ∈ G j) :
    UniformTree env (fun j =>
      (successorLaw (hi j) (ha j) (hb j) (hx j) (l j) (r j) (e j) (t j)).erase) := by
  direct_tree h
  all_goals
    intro j
    first
    | solve | apply sameTail; simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq] <;> rfl
    | apply sameTail; simp only [instN,substN,subTerm,reopenTerm,ZF.push_zero]

theorem isInductiveTree (a b : I → Nat) (h : Context env G)
    (r : ∀ j, bank 0 ∈ G j) (t : ∀ j, (inductiveSet 0).neg ∈ G j) :
    UniformTree env (fun j => (isInductive (m := b j) (Nat.succ_pos (a j)) (r j) (t j)).erase) := by
  direct_tree h
  all_goals
    intro j
    apply sameTail
    simp only [Rows.successor,alternative,all,F.iff,imp,inst,rename,
      Agreement.renameBelongs,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq] <;> rfl

end TimeTravelZF.Arithmetic.Certificate.Varying