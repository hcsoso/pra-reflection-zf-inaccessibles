import TimeTravelZF.CertificateVaryingRefl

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

set_option maxHeartbeats 450000

theorem generalRefl (a b : I → Nat) (x : Nat) (h : Context env G)
    (hx : ∀ j, x < a j) (bad : ∀ j, (sameAt x x).neg ∈ G j) :
    UniformTree env (fun j => (sameRefl (m := b j) (hx j) (bad j)).erase) := by
  vary_tree h
  all_goals intro j; simp only [Der.cancel,criterionInst,List.map_cons]

theorem generalJoin (a b : I → Nat) (x y z : Nat) (h : Context env G)
    (hx : ∀ j, x < a j) (hy : ∀ j, y < a j) (hz : ∀ j, z < a j)
    (l : ∀ j, sameAt x y ∈ G j) (r : ∀ j, sameAt z y ∈ G j)
    (bad : ∀ j, (sameAt x z).neg ∈ G j) :
    UniformTree env (fun j =>
      (sameJoin (m := b j) (hx j) (hy j) (hz j) (l j) (r j) (bad j)).erase) := by
  vary_tree h
  all_goals intro j; first | rfl | simp only [Der.cancel,criterionInst,List.map_cons]

end TimeTravelZF.Arithmetic.Certificate.Varying