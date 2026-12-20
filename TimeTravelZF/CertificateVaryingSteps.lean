import TimeTravelZF.CertificateVaryingBank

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
set_option maxHeartbeats 120000

theorem rawMemberTree (a b : I → Nat) (x y : Nat) (h : Context env G)
    (hx : ∀ j, x < a j) (pos : ∀ j, F.mem x y ∈ G j)
    (bad : ∀ j, (belongsAt x y).neg ∈ G j) :
    UniformTree env (fun j => (rawBelongs (m := b j) (hx j) (pos j) (bad j)).erase) := by
  direct_tree h
  all_goals intro j; simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]

theorem emptyTree (a b : I → Nat) (h : Context env G)
    (r : ∀ j, bank 0 ∈ G j) (t : ∀ j, (containsEmpty 0).neg ∈ G j) :
    UniformTree env (fun j => (Rows.empty (m := b j) (Nat.succ_pos (a j)) (r j) (t j)).erase) := by
  direct_tree h
  all_goals intro j; simp only [inst,all,rename,renameBelongs,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq] <;> rfl

theorem ruleOutTree (a b : I → Nat) (x y : Nat) (i : Num) (_h : Context env G)
    (hx : ∀ j, x < a j) (hy : ∀ j, y < a j)
    (p : ∀ j, F.row i x ∈ G j) (q : ∀ j, F.row i y ∈ G j)
    (r : ∀ j, (sameAt x y).neg ∈ G j) (s : ∀ j, (failure i).neg ∈ G j) :
    UniformTree env (fun j =>
      (Rows.ruleOut (m := b j) (hx j) (hy j) (p j) (q j) (r j) (s j)).erase) := by
  direct_tree _h
  all_goals
    intro j
    simp only [inst,rename,renameSameAt]
    <;> rfl


theorem sameTail {A B : F} {Δ : Ctx} (h : A = B) : A :: Δ = B :: Δ := congrArg (· :: Δ) h

theorem forthTree (a b : I → Nat) (h : Context env G)
    (c : ∀ j, Agreement.law 2 ∈ G j) (cl : ∀ j, closedUnderMembers 3 ∈ G j)
    (x : ∀ j, F.mem 1 3 ∈ G j) (y : ∀ j, F.mem 0 3 ∈ G j)
    (p : ∀ j, agree 1 0 ∈ G j) (q : ∀ j, (leftMatch 2 1 0).neg ∈ G j) :
    UniformTree env (fun j =>
      (Agreement.forth (n := a j) (m := b j) (c j) (cl j) (x j) (y j) (p j) (q j)).erase) := by
  direct_tree h
  all_goals
    intro j
    apply sameTail
    simp only [inst,Agreement.restricted,all,F.iff,imp,rename,renameAgree,renameBelongs,
      renameSameAt,ZF.push_zero,ZF.push_succ,id_eq] <;> rfl

theorem backTree (a b : I → Nat) (h : Context env G)
    (c : ∀ j, Agreement.law 2 ∈ G j) (cl : ∀ j, closedUnderMembers 3 ∈ G j)
    (x : ∀ j, F.mem 1 3 ∈ G j) (y : ∀ j, F.mem 0 3 ∈ G j)
    (p : ∀ j, agree 1 0 ∈ G j) (q : ∀ j, (rightMatch 2 1 0).neg ∈ G j) :
    UniformTree env (fun j =>
      (Agreement.back (n := a j) (m := b j) (c j) (cl j) (x j) (y j) (p j) (q j)).erase) := by
  direct_tree h
  all_goals
    intro j
    apply sameTail
    simp only [inst,Agreement.restricted,all,F.iff,imp,rename,renameAgree,renameBelongs,
      renameSameAt,ZF.push_zero,ZF.push_succ,id_eq] <;> rfl

end TimeTravelZF.Arithmetic.Certificate.Varying