import TimeTravelZF.CertificateVaryingRows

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

set_option maxHeartbeats 30000 in
theorem supplyMember (a b : I → Nat) (h : Context env G) (w : Values env K)
    (hk : ∀ j, K j < a j)
    (ind : ∀ j, inductiveSet (K j+1) ∈ G j)
    (r : ∀ j, represents (.var 0) 0 ∈ G j)
    (bad : ∀ j, (belongsAt 0 (K j+1)).neg ∈ G j) :
    UniformTree env (fun j =>
      (representedMember (n := a j+1) (m := b j+1) (by simp [width]) (Nat.succ_pos _)
        (Nat.succ_lt_succ (hk j)) (ind j) (r j) (bad j)).erase) := by
  have g := (h.object.add (sameAt 1 0)).add (.row (.var 0) 0)
  have t := moveTree (fun j => a j+2) (fun j => b j+1) (w.next.member.add g) w.next
    (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_lt_succ (Nat.succ_pos _))
    (fun _ => tail (List.mem_cons_self ..)) (fun _ => List.mem_cons_self ..)
    (fun j => List.mem_cons_of_mem _ (moreDenied (bad j)))
  have u := rowsTree (fun j => a j+2) (fun j => b j+1) (w.next.member.neg.add g) w.next
    (fun j => Nat.succ_lt_succ (Nat.succ_lt_succ (hk j))) (fun _ => Nat.succ_pos _)
    (fun _ => by simp [width]) (fun j => List.mem_cons_of_mem _ (upInd (ind j)))
    (fun _ => List.mem_cons_of_mem _ (List.mem_cons_self ..)) (fun _ => List.mem_cons_self ..)
  exact UniformTree.witness ((F.row (.var 0) 0).conj (sameAt 1 0))
    (UniformTree.unpack (.row (.var 0) 0) (sameAt 1 0) (UniformTree.keep g (w.next.member.cut t u)))

structure Writer where
  n : Nat
  m : Nat
  k : Nat
  Γ : Ctx
  A : Signed.Formula
  hk : k < n
  child : Nat

namespace Writer
def input (j : Writer) := three (state true j.k (.ex j.A) j.Γ) j.child 0
def ctx (j : Writer) := memberCtx j.k j.A j.Γ
theorem context : Context input ctx := by
  refine ⟨double (inductivePart (widthAt (.var 0))) (otherPart (widthAt (.var 0)))
    (onLeft (.var 0)),fun j => ?_⟩
  have h : eval (input j) (.var 0) = state true j.k (.ex j.A) j.Γ := tEq _ _ _
  exact doubleEq (inductivePartEq (widthEq h)) (otherPartEq (widthEq h))
    (extend (denyEq (memberEq (widthEq h))) (splitLevelEq h))
theorem width : Values input Writer.k := ⟨widthAt (.var 0),fun _ => widthEq (tEq _ _ _)⟩

theorem generate : ∃ r, GiveAux r := by
  obtain ⟨r,h⟩ := supplyMember Writer.n Writer.m context width Writer.hk
    (fun _ => List.mem_cons_self ..) (fun _ => tail (tail (List.mem_cons_self ..)))
    (fun _ => tail (List.mem_cons_self ..)) context
  exact ⟨r,fun n m k Γ A hk j => h ⟨n,m,k,Γ,A,hk,j⟩⟩
end Writer

theorem wrappers : ∃ binder, Wrappers binder := by
  obtain ⟨l,i⟩ := Reader.generate
  obtain ⟨r,e⟩ := Writer.generate
  obtain ⟨w,j⟩ := rowAux
  exact ⟨_,BinderCode.both i e j⟩

end TimeTravelZF.Arithmetic.Certificate.Varying