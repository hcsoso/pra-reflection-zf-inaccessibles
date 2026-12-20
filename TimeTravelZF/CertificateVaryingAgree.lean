import TimeTravelZF.CertificateVaryingSteps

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
set_option maxHeartbeats 95000

theorem encodeTree (a b : I → Nat) (x : Nat) (T : ZF.Formula) (h : Context env G)
    (sc : ∀ j, T.Scoped (a j+2)) (hx : ∀ j, x < a j) (p : ∀ j, (codeExists T x).neg ∈ G j) :
    UniformTree env (fun j => (Relation.encode (m := b j) (sc j) (hx j) (p j)).erase) := by
  vary_tree h
  all_goals intro j; simp only [Der.cancel,criterionInst,List.map_cons]

theorem bisimTree (a b : I → Nat) (h : Context env G)
    (c : ∀ j, Agreement.law 0 ∈ G j) (cl : ∀ j, closedUnderMembers 1 ∈ G j)
    (q : ∀ j, (bisimAt 0).neg ∈ G j) :
    UniformTree env (fun j =>
      (Agreement.bisim (n := a j) (m := b j) (c j) (cl j) (q j)).erase) := by
  direct_tree h
  all_goals
    intro j
    apply sameTail
    simp only [inst,Agreement.restricted,all,F.iff,imp,rename,renameAgree] <;> rfl

theorem agreeTree (a b : I → Nat) (x y : Nat) (h : Context env G)
    (hx : ∀ j, x < a j) (hy : ∀ j, y < a j)
    (p : ∀ j, agree x y ∈ G j) (q : ∀ j, (sameAt x y).neg ∈ G j) :
    UniformTree env (fun j =>
      (sameOfAgree (m := b j) (hx j) (hy j) (p j) (q j)).erase) := by
  direct_tree h
  all_goals
    intro j
    first | solve | simp only [List.map_cons,codeZero,Der.cancel]
          | apply sameTail; simp only [inst,Agreement.restricted,all,F.iff,imp,
              rename,renameAgree] <;> rfl

theorem noFailureTree (a b : I → Nat) (i : Num) (h : Context env G)
    (hi : ∀ j, width i ≤ b j) (p : ∀ j, failure i ∈ G j) :
    UniformTree env (fun j => (Rows.noFailure (n := a j) (hi j) (p j)).erase) := by
  direct_tree h
  all_goals
    intro j
    first
    | solve | apply sameTail; simp only [instN,substN,substFailure,inst,rename,renameSameAt,
        ZF.push_zero,ZF.push_succ,id_eq] <;> rfl
    | simp only [List.map_cons]

theorem equivalentTree (a b : I → Nat) (x y : Nat) (i : Num) (h : Context env G)
    (hi : ∀ j, width i ≤ b j) (hx : ∀ j, x < a j) (hy : ∀ j, y < a j)
    (p : ∀ j, F.row i x ∈ G j) (q : ∀ j, F.row i y ∈ G j)
    (r : ∀ j, (sameAt x y).neg ∈ G j) :
    UniformTree env (fun j => (Rows.equivalent (hi j) (hx j) (hy j) (p j) (q j) (r j)).erase) := by
  direct_tree h

end TimeTravelZF.Arithmetic.Certificate.Varying