import TimeTravelZF.CertificateVaryingSame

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

set_option maxHeartbeats 60000
theorem bankIndexTree (a b : I → Nat) (h : Context env G)
    (r : ∀ j, bank 0 ∈ G j) (s : ∀ j, belongsAt 1 0 ∈ G j)
    (t : ∀ j, (hasIndex 1).neg ∈ G j) :
    UniformTree env (fun j => (bankIndex (n := a j) (m := b j) (r j) (s j) (t j)).erase) := by
  vary_tree h
  all_goals intro j; simp only [instN,substRep,inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]


def selectClash (C D : F) (a : C ∈ Γ) (b : C.neg ∈ Γ) (e : D.neg ∈ Γ) : Der n m Γ :=
  if h : D ∈ Γ then .clash h e else .keep (Δ := [C,C.neg]) (by simp [a,b])
    (.clash (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem selectClashTree (a b : I → Nat) (h : Context env G)
    (r : ∀ j, C ∈ G j) (s : ∀ j, C.neg ∈ G j) (t : ∀ j, D.neg ∈ G j) :
    UniformTree env (fun j =>
      (selectClash (n := a j) (m := b j) C D (r j) (s j) (t j)).erase) := by
  vary_tree h

end TimeTravelZF.Arithmetic.Certificate.Varying